"""Simultaneous row sparsity after an algebraic change of basis.

The input is rational. The middle word may be empty. A negative answer
only excludes this particular certificate for slow growth. Gröbner bases
can be expensive even at small ranks. To limit that stage, supply a
maximum symbolic rank. No calls to numerical eigensolvers are needed.
"""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import re

from sympy import Matrix, MatrixBase, QQ, Rational, eye, groebner, symbols, zeros


@dataclass(frozen=True)
class HiddenBasis:
    """Counts are independent prefix and image states of the reported test.

    Early form tests use symmetric matrices. The general test uses
    symmetric squares of flattened matrices. Failed preliminary attempts
    do not contribute to these counts.
    """

    sparse: bool | None
    method: str
    states: int
    outputs: int


def _scalar(x):
    if isinstance(x, Rational):
        return x
    if type(x) is str and re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", x):
        x = Fraction(x)
    if type(x) not in (int, Fraction):
        raise ValueError("expected exact rational entries")
    return Rational(x)


def _matrix(x):
    if isinstance(x, MatrixBase):
        return Matrix(x.rows, x.cols, [_scalar(t) for t in x])
    return Matrix([[_scalar(t) for t in row] for row in x])


def _retain(x, echelon):
    """Incrementally test the symmetric square of the flattened matrix."""
    entries = [(i, t) for i, t in enumerate(x) if t]
    v = {(i, j): a*b for i, a in entries for j, b in entries if i <= j}
    return _new_vector(v, echelon)


def _new_vector(v, echelon):
    while v:
        pivot = min(v)
        factor = v[pivot]
        if pivot not in echelon:
            echelon[pivot] = {i: a/factor for i, a in v.items()}
            return True
        for i, b in echelon[pivot].items():
            t = v.get(i, 0) - factor*b
            if t:
                v[i] = t
            else:
                del v[i]
    return False


def _outputs(gens, c, r):
    # X -> X A and X -> X C are linear. Their symmetric squares are
    # linear as well, so discarded directions never need extending.
    # Keep original matrices for extensions, never elimination residues.
    todo = deque([r])
    prefixes, images, outputs = {}, {}, []
    n = r.rows*r.cols
    while todo:
        x = todo.popleft()
        if not _retain(x, prefixes):
            continue
        y = x*c
        if _retain(y, images):
            outputs.append(y)
        if len(prefixes) == n*(n+1)//2:
            break
        todo.extend(x*a for a in gens)
    return len(prefixes), outputs


def _sparse(y):
    return all(sum(t != 0 for t in row) <= 1 for row in y.tolist())


def _separates(y):
    # An invertible row-sparse matrix is monomial. A permutation cycle
    # of length j > 1 gives a repeated eigenvalue in the j-th power.
    z = y
    for _ in range(y.rows):
        if not z.charpoly().is_sqf:
            return False
        z = z*y
    return True


def _forms(y):
    """Generate the diagonal forms in eigenvector coordinates over Q."""
    # The symmetric solutions of Y^T S = S Y become exactly the diagonal
    # forms in eigenvector coordinates. Preserving these forms as a space
    # under Z^T S Z is equivalent to row sparsity of Z in those coordinates.
    k = y.rows
    pairs = [(i, j) for i in range(k) for j in range(i, k)]
    columns = []
    for i, j in pairs:
        s = zeros(k)
        s[i, j] = s[j, i] = 1
        d = y.T*s - s*y
        columns.append([d[a, b] for a, b in combinations(range(k), 2)])
    for vector in Matrix(columns).T.nullspace():
        s = zeros(k)
        for (i, j), t in zip(pairs, vector):
            s[i, j] = s[j, i] = t
        yield s


def _preserves(y, u):
    return y.T*u == u*y


def _retain_form(x, echelon):
    return _new_vector({(i, j): x[i, j] for i in range(x.rows)
                        for j in range(i, x.cols) if x[i, j]}, echelon)


def _form_closure(gens, c, r, y):
    # For a separating y, use a rational basis of all diagonal forms
    # in eigenvector coordinates. Otherwise test the given coordinates.
    k, d = r.shape
    if y is None:
        seeds = (r[i, :].T*r[i, :] for i in range(k))
        method = "given basis"
    else:
        seeds = (r.T*s*r for s in _forms(y))
        method = "separating spectrum"
    todo = deque(seeds)
    prefixes, images = {}, {}
    while todo:
        x = todo.popleft()
        if not _retain_form(x, prefixes):
            continue
        u = c.T*x*c
        if _retain_form(u, images):
            if not (u.is_diagonal() if y is None else _preserves(y, u)):
                return HiddenBasis(False, method, len(prefixes), len(images))
        if len(prefixes) == d*(d+1)//2:
            break
        todo.extend(a.T*x*a for a in gens)
    return HiddenBasis(True, method, len(prefixes), len(images))


def _early(gens, c, r):
    # Check cheap anchors before ever materializing a flattened lift.
    given = True
    for a in (None, *gens):
        y = r*c if a is None else r*a*c
        if not _sparse(y):
            given = False
        if y.det() != 0 and _separates(y):
            return _form_closure(gens, c, r, y)
    if given:
        result = _form_closure(gens, c, r, None)
        if result.sparse:
            return result
    return None


def _quick(outputs, k):
    if all(_sparse(y) for y in outputs):
        return True, "given basis"
    if len(outputs) == k*k*(k*k+1)//2:
        return False, "full quadratic span"
    for y in outputs:
        if y.det() == 0:
            continue
        if _separates(y):
            ok = all(_preserves(y, z.T*s*z) for s in _forms(y) for z in outputs)
            return ok, "separating spectrum (lifted)"
        # Every invertible monomial matrix is diagonalizable in
        # characteristic zero. Test via the squarefree characteristic part.
        t = zeros(k)
        for a in y.charpoly().sqf_part().all_coeffs():
            t = t*y + a*eye(k)
        if not t.is_zero_matrix:
            return False, "nonsemisimple unit"
    # Each nonzero rank-one output forces one row line of the new basis.
    lines = {}
    for y in outputs:
        if y.rank() != 1:
            continue
        row = next(row for row in y.tolist() if any(row))
        a = next(t for t in row if t)
        lines[tuple(t/a for t in row)] = None
        if len(lines) > k:
            return False, "too many row lines"
    if lines:
        p = Matrix(list(lines))
        if p.rank() < len(lines):
            return False, "dependent row lines"
        if p.rows == k:
            q = p.inv()
            return all(_sparse(p*y*q) for y in outputs), "forced row lines"
    return None


def _symbolic(outputs, k):
    # A nonzero determinant has a nonzero permutation term. Permuting and
    # scaling rows of P preserves the condition, so we may impose P_ii=1.
    off = symbols(f"p0:{k*(k-1)}")
    it = iter(off)
    p = Matrix(k, k, lambda i, j: 1 if i == j else next(it))
    inv = symbols(f"q0:{k*k}")
    q = Matrix(k, k, inv)
    equations = list(p*q - eye(k))
    for y in outputs:
        z = p*y*q
        for i in range(k):
            equations.extend(z[i, a]*z[i, b] for a, b in combinations(range(k), 2))
    # Weak Nullstellensatz over QQ. The reduced basis of the unit ideal
    # consists of 1, and only that ideal has no algebraic point.
    basis = groebner(equations, *off, *inv, domain=QQ, order="grevlex")
    return not basis.contains(Rational(1))


def hidden_basis(gens, c, r, *, max_symbolic_rank=None, shortcuts=True):
    """Test whether some invertible P makes P R A_w C P^-1 row sparse for all w.

    C has shape d by k and R has shape k by d. Every generator is d by d.
    The basis is over the algebraic closure of Q. An optional nonnegative
    rank cap applies only to the Gröbner stage. None means inconclusive
    when this cap blocks that stage. No cap is imposed by default.
    """
    if max_symbolic_rank is not None and (
        type(max_symbolic_rank) is not int or max_symbolic_rank < 0
    ):
        raise ValueError("expected a nonnegative symbolic rank cap")
    c, r = _matrix(c), _matrix(r)
    d, k = c.shape
    gens = tuple(_matrix(a) for a in gens)
    if d < 1 or r.shape != (k, d) or any(a.shape != (d, d) for a in gens):
        raise ValueError("incompatible input dimensions")
    if shortcuts and k > 1:
        first = _early(gens, c, r)
        if first is not None:
            return first
    states, outputs = _outputs(gens, c, r)
    answer = _quick(outputs, k) if shortcuts or k <= 1 else None
    if answer is None:
        if max_symbolic_rank is not None and k > max_symbolic_rank:
            answer = None, "symbolic rank cap"
        else:
            answer = _symbolic(outputs, k), "Groebner"
    return HiddenBasis(*answer, states, len(outputs))

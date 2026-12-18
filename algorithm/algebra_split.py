"""Exact central quotients of finite-dimensional rational matrix algebras.

Supply a list spanning the algebra together with the identity. The span
must already be closed under multiplication. For local slices R U C it
suffices to let U run over a basis of the unital word algebra, since
the intervening product C R is a generator. Redundant slices are fine.

All coordinates use row-major order. The projection is defined on the
algebra. Its values on arbitrary matrices outside the algebra are irrelevant.
"""

from dataclasses import dataclass
from itertools import chain
from math import lcm
from operator import index

from sympy import Matrix, eye, zeros


def _flat(x):
    return x.reshape(x.rows * x.cols, 1)


def _columns(x):
    """A basis of original columns, retaining their input bit lengths."""
    if not x.cols:
        return x
    return x.extract(range(x.rows), x.rref()[1])


def _matrices(columns, r):
    return tuple(columns[:, j].reshape(r, r) for j in range(columns.cols))


def _algebra(slices, dim):
    data = iter(slices)
    if dim is None:
        try:
            first = Matrix(next(data))
        except StopIteration:
            raise ValueError("supply dim for an empty slice family") from None
        dim = first.rows
        data = chain((first,), data)
    r = index(dim)
    if r < 0:
        raise ValueError("negative matrix dimension")
    # Maintain a basis, including the identity. At most r^2 original
    # columns are needed even if many more slices are supplied.
    cols = _flat(eye(r)) if r else zeros(0, 0)
    pending = []
    for obj in data:
        x = Matrix(obj)
        if x.shape != (r, r) or not all(v.is_Rational is True for v in x):
            raise ValueError("expected square rational matrices of equal size")
        if cols.cols < r * r:
            pending.append(_flat(x))
            if len(pending) >= max(16, cols.cols):
                cols = _columns(Matrix.hstack(cols, *pending))
                pending = []
    if pending:
        cols = _columns(Matrix.hstack(cols, *pending))
    return r, cols, _matrices(cols, r)


def _central_ideal(r, columns, basis):
    """Return a basis matrix for K, the largest ideal contained in the center.

    For x in the center, [x a,b] = x [a,b]. Thus x belongs to K iff it
    is central and kills the column space of every simple commutator.
    """
    m = len(basis)
    if m <= 1:
        return columns
    equations = zeros(0, m)
    images = zeros(r, 0)
    for y in basis[1:]:
        comm = [x * y - y * x for x in basis]
        if all(t.is_zero_matrix for t in comm):
            continue
        block = Matrix.hstack(*map(_flat, comm))
        equations = _columns(equations.T.row_join(block.T)).T
        if equations.rows == m - 1:
            # The center is scalar and a nonzero commutator was seen.
            return zeros(r * r, 0)
        images = _columns(Matrix.hstack(images, *comm))
        if images.cols == r:
            return zeros(r * r, 0)
    if not images.cols:
        return columns
    kill = Matrix.hstack(*(_flat(x * images) for x in basis))
    ker = equations.col_join(kill).nullspace()
    return columns * Matrix.hstack(*ker) if ker else zeros(r * r, 0)


def _quotient(columns, ideal):
    """On A choose independent coordinates, then annihilate K in them."""
    m = columns.cols
    if m == ideal.cols:
        return zeros(0, columns.rows)
    pivots = columns.T.rref()[1]
    if ideal.cols:
        restriction = ideal.extract(pivots, range(ideal.cols))
        compact = Matrix.hstack(*restriction.T.nullspace()).T
        # Scale each rational row independently to integral coefficients.
        for j in range(compact.rows):
            row = compact[j, :]
            compact[j, :] = row * lcm(*(int(x.q) for x in row))
    else:
        compact = eye(m)
    result = zeros(compact.rows, columns.rows)
    for j, col in enumerate(pivots):
        result[:, col] = compact[:, j]
    return result


def central_projection(slices, dim=None):
    """Independent rows H with H vec(x)=0 iff x in K, for x in A.

    K = {x in A | [x a,b]=0 for every a,b in A}. The number of rows is
    dim A - dim K and can be zero. Pass dim if the iterable is empty.
    The span of the supplied matrices and identity must be an algebra.
    """
    r, columns, basis = _algebra(slices, dim)
    return _quotient(columns, _central_ideal(r, columns, basis))


def _unit(ideal, r):
    """Return the identity of the largest central direct factor.

    On W = K^r Q^r the equality K W = W holds by finite dimension.
    Write a basis of W in terms of itself with coefficients in K. The
    adjugate identity over the commutative algebra Q I + K gives an
    element I-h annihilating W with h in K. Solve for such an h directly.
    Then h^r has image W and fixes W pointwise, so it is idempotent.
    """
    if not ideal:
        return zeros(r)
    w = eye(r)
    for _ in range(r):
        nxt = _columns(Matrix.hstack(*(x * w for x in ideal)))
        if not nxt.cols:
            return zeros(r)
        if nxt.cols == w.cols:
            break
        w = nxt
    system = Matrix.hstack(*(_flat(x * w) for x in ideal))
    coeff, free = system.gauss_jordan_solve(_flat(w))
    coeff = coeff.xreplace({v: 0 for v in free})
    h = sum((a * x for a, x in zip(coeff, ideal)), zeros(r))
    return h ** r


@dataclass(frozen=True)
class CentralSplit:
    """Exact decomposition data, each tuple of matrices is a basis.

    For e = idempotent, A = e A + (I-e) A is a direct product, and e A
    is commutative. The ideal K is the direct sum of e A and remainder.
    The latter is nilpotent of exponent at most r in positive dimension.
    The quotient projection also drops this possibly nonsplit part.
    """
    algebra: tuple
    ideal: tuple
    projection: Matrix
    idempotent: Matrix
    residual: Matrix
    remainder: tuple


def central_split(slices, dim=None):
    """Construct the quotient and a commuting direct factor certificate.

    The span of the supplied matrices and identity must be an algebra.
    """
    r, columns, basis = _algebra(slices, dim)
    kernel = _central_ideal(r, columns, basis)
    ideal = _matrices(kernel, r)
    e = _unit(ideal, r)
    residual = eye(r) - e
    tail = _columns(Matrix.hstack(*(_flat(residual * x) for x in ideal))) if ideal else kernel
    return CentralSplit(basis, ideal, _quotient(columns, kernel), e, residual,
                        _matrices(tail, r))

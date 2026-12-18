"""Decide finiteness for rational matrix groups by exact linear algebra.

The two tests are boundedness over the reals and existence of a full lattice.
No group order bound, torsion search or enumeration of the group is needed.
The dimension, number of generators and bit lengths may all vary.

The polynomial bit bound is for the algorithm with rational elimination and
modular column Hermite normal form. An implementation uses SymPy for these
operations. All products chosen for the algebra basis have length below n^2.
Clearing one common input denominator thus gives polynomial bit bounds on
their entries. Elimination pivots and the entries of the Schur complements
are ratios of minors. The Gram determinant and the scale K below consequently
have polynomial bit length by the determinant bound. Each strict enlargement
of the lattice halves its index or better, giving at most n log_2 K strict
steps. The HNF has entries bounded by K^n, which is also a known multiple
of each index and serves as a modulus for HNF computation.
"""

from math import lcm
from operator import index

from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form


def _integral(matrix):
    return all(x.is_Integer for x in matrix)


def _form_difference(t, pairs):
    """Matrix of H -> transpose(t) H t - H in upper triangle coordinates."""
    rows = []
    for i, j in pairs:
        rows.append([
            t[k, i] * t[l, j] + (t[l, i] * t[k, j] if k != l else 0)
            for k, l in pairs
        ])
    return Matrix(rows) - eye(len(pairs))


def _positive_form(generators):
    """Find the unique invariant representative of I modulo differences.

    For a finite group the averaging operator projects onto the fixed space
    and kills the images of all the differences. Every word acts as the
    identity modulo their sum D by telescoping, so the kernel equals D.
    In particular the average of I is the unique solution and is positive.
    For any input an accepted solution supplies an invariant positive form.
    """
    n = generators[0].rows
    if all(t.T * t == eye(n) for t in generators):
        return True
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    m = len(pairs)
    diffs = [_form_difference(t, pairs) for t in generators]
    # Each column of every difference lies in D. Test H-I in D against
    # a basis of the annihilator, using the ordinary coordinate pairing.
    annihilator = Matrix.vstack(*(d.T for d in diffs)).nullspace()
    if not annihilator:
        return False
    constraints = Matrix.hstack(*annihilator).T
    unit = Matrix([int(i == j) for i, j in pairs])
    fixed = Matrix.vstack(*diffs)
    system = fixed.row_join(zeros(fixed.rows, 1)).col_join(
        constraints.row_join(constraints * unit)
    )
    reduced, pivots = system.rref()
    if pivots != tuple(range(m)):
        return False
    h = zeros(n)
    for a, (i, j) in enumerate(pairs):
        h[i, j] = h[j, i] = reduced[a, m]
    while h.rows > 1:
        if h[0, 0] <= 0:
            return False
        h = h[1:, 1:] - (h[1:, :1] * h[:1, 1:]) / h[0, 0]
    return bool(h[0, 0] > 0)


def _word_basis(generators):
    """Span the unital algebra, keeping original products as basis vectors."""
    n = generators[0].rows
    basis = [eye(n)]
    echelon = [(0, list(basis[0]))]
    cursor = 0
    while cursor < len(basis) and len(basis) < n * n:
        left = basis[cursor]
        cursor += 1
        for t in generators:
            candidate = left * t
            row = list(candidate)
            for pivot, normalized in echelon:
                factor = row[pivot]
                if factor:
                    row = [x - factor * y for x, y in zip(row, normalized)]
            pivot = next((i for i, x in enumerate(row) if x), None)
            if pivot is not None:
                echelon.append((pivot, [x / row[pivot] for x in row]))
                basis.append(candidate)
                if len(basis) == n * n:
                    break
    return basis


def _denominator_bound(generators):
    """Return a necessary common denominator for all words, or 0 on failure.

    In a finite rational group each trace is a rational algebraic integer.
    The adjoint for the invariant positive form sends each group element to
    its inverse. The algebra is therefore closed under adjoint, and positivity
    of tr(X X*) for X nonzero gives a nonsingular trace pairing. Pairing a
    word with each B_i gives an integral vector, so its coordinates in B
    have denominators dividing |det G| by Cramer's rule.
    """
    basis = _word_basis(generators)
    gram = Matrix([list(b) for b in basis]) * Matrix([list(b.T) for b in basis]).T
    if not _integral(gram):
        return 0
    det = abs(int(gram.det(method="domain-ge")))
    return det * lcm(*(int(x.q) for b in basis for x in b))


def _stable_lattice(generators, scale):
    """Close scale Z^n under the generators inside Z^n using column HNF.

    Every column is an integral combination of scaled word images of the
    standard basis. A nonintegral column thus refutes the denominator bound.
    """
    n = generators[0].rows
    lattice = scale * eye(n)
    modulus = scale ** n
    while True:
        images = [t * lattice for t in generators]
        if not all(_integral(image) for image in images):
            return False
        # Integral entries from a product over QQ may retain domain QQ.
        columns = Matrix(Matrix.hstack(lattice, *images).tolist())
        enlarged = hermite_normal_form(columns, D=modulus)
        if enlarged == lattice:
            return True
        lattice = enlarged


def finite_action(generators, dim=None):
    """Decide whether the given invertible rational matrices generate a finite group.

    Accept a finite iterable of exact square matrices of one dimension.
    Empty input and dimension zero give the trivial group. A supplied dim
    must match. Malformed, inexact and singular inputs raise ValueError.
    On success the images of each lattice basis vector form a bounded
    subset of a discrete lattice, so only finitely many products exist.
    A finite monoid of invertible matrices is a group.
    """
    if dim is not None:
        dim = index(dim)
        if dim < 0:
            raise ValueError("negative dimension")
    matrices = []
    for generator in generators:
        t = Matrix(generator)
        if dim is None:
            dim = t.rows
        if t.shape != (dim, dim) or not all(x.is_Rational for x in t):
            raise ValueError("expected square rational matrices of the same dimension")
        if t != eye(dim):
            matrices.append(t)
    if not matrices:
        return True
    dets = [t.det(method="domain-ge") for t in matrices]
    if any(d == 0 for d in dets):
        raise ValueError("singular matrix in group generators")
    if any(abs(d) != 1 for d in dets) or any(not t.trace().is_Integer for t in matrices):
        return False
    if not _positive_form(matrices):
        return False
    if all(_integral(t) for t in matrices):
        return True
    scale = _denominator_bound(matrices)
    return scale > 0 and _stable_lattice(matrices, scale)

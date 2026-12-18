"""Virtual nilpotence of finitely generated rational matrix groups.

All spaces have rational bases stored as columns, with matrices flattened
in row-major order. The algorithm separates the finite simple constituents
of the conjugation representation, then takes account of their extensions.
The implementation uses SymPy for exact linear algebra and elementary
polynomial operations, with a deterministic rational splitting algorithm.
"""

from itertools import combinations

from sympy import Matrix, Poly, QQ, Symbol, diag, eye, kronecker_product, zeros

if __package__:
    from .finite_action import _word_basis, finite_action
    from .split_exact import split_squarefree
else:
    from finite_action import _word_basis, finite_action
    from split_exact import split_squarefree


def _flat(x):
    return x.reshape(x.rows * x.cols, 1)


def _basis(columns):
    """Keep original columns so repeated products have controlled heights."""
    pivots = columns.rref()[1]
    return columns.extract(range(columns.rows), pivots)


def _kernel(x):
    vectors = x.nullspace()
    return Matrix.hstack(*vectors) if vectors else zeros(x.cols, 0)


def _actions(gens, space):
    """Coordinate matrices of operators preserving a full-column-rank basis."""
    pivots = space.T.rref()[1]
    inverse = space.extract(pivots, range(space.cols)).inv()
    return [inverse * g.extract(pivots, range(g.cols)) * space for g in gens]


def _radical(algebra):
    """In characteristic zero the trace radical here is the Jacobson radical."""
    n = algebra[0].rows
    a = Matrix.hstack(*map(_flat, algebra))
    b = Matrix.hstack(*(_flat(x.T) for x in algebra))
    return [(a * v).reshape(n, n) for v in (b.T * a).nullspace()]


def _products(operators, space):
    if not operators:
        return zeros(space.rows, 0)
    return _basis(Matrix.hstack(*(x * space for x in operators)))


def _graded(algebra, gens):
    """Represent the semisimple quotient faithfully on the radical layers.

    A kernel element lowers the filtration strictly. The kernel is thus a
    nilpotent ideal, and it contains the radical by construction.
    """
    radical = _radical(algebra)
    if not radical:
        return algebra, gens
    current = eye(algebra[0].rows)
    layers = []
    while current.cols:
        lower = _products(radical, current)
        if lower.cols >= current.cols:
            raise ArithmeticError("radical filtration failed to descend")
        merged = lower.row_join(current)
        complement = merged.rref()[1][lower.cols:]
        layers.append(merged.extract(range(current.rows), complement))
        current = lower
    change = Matrix.hstack(*layers)
    inverse = change.inv()

    def project(x):
        y = inverse * x * change
        blocks = []
        start = 0
        for layer in layers:
            end = start + layer.cols
            blocks.append(y[start:end, start:end])
            start = end
        return diag(*blocks)

    return list(map(project, algebra)), list(map(project, gens))


def _center(graded, gens):
    n = gens[0].rows
    vectors = _basis(Matrix.hstack(*map(_flat, graded)))
    basis = [vectors[:, i].reshape(n, n) for i in range(vectors.cols)]
    equations = Matrix.vstack(*(
        Matrix.hstack(*(_flat(x * g - g * x) for x in basis)) for g in gens
    ))
    return [(vectors * v).reshape(n, n) for v in equations.nullspace()]


def _component_vectors(center):
    """Yield a nonzero vector per rational simple component.

    The q embeddings of the center separate on the supplied basis. Any
    pair collides for at most q-1 parameters on the polynomial curve
    z(t) = z_0 + t z_1 + ... + t^(q-1) z_(q-1). A separating element
    has square-free characteristic part of degree q on the graded module.
    """
    q = len(center)
    n = center[0].rows
    if q == 1:
        yield eye(n)[:, 0]
        return
    symbol = Symbol("x")
    for t in range((q - 1) * (q * (q - 1) // 2) + 1):
        z = sum((t ** i * x for i, x in enumerate(center)), zeros(n))
        poly = Poly(z.charpoly(symbol).as_expr(), symbol, domain=QQ).sqf_part()
        if poly.degree() == q:
            break
    else:
        raise ArithmeticError("failed to separate central characters")
    for f in split_squarefree(poly):
        # The complementary polynomial kills all other simple components.
        image = zeros(n)
        for coeff in poly.exquo(f).all_coeffs():
            image = image * z + coeff * eye(n)
        yield next(image[:, j] for j in range(n) if not image[:, j].is_zero_matrix)


def _virtual_unipotent(gens):
    """Largest invariant subspace with virtually unipotent action."""
    n = gens[0].rows
    algebra = _word_basis(gens)
    graded, semisimple = _graded(algebra, gens)
    center = _center(graded, semisimple)
    good = []
    all_finite = True
    for v in _component_vectors(center):
        cyclic = _basis(Matrix.hstack(*(x * v for x in graded)))
        # Each nonzero module over a simple algebra is faithful.
        if finite_action(_actions(semisimple, cyclic)):
            good.append(cyclic)
        else:
            all_finite = False
    if all_finite:
        return eye(n)
    if not good:
        return zeros(n, 0)
    # I is the preimage of the sum of the infinite simple components.
    # In particular it includes the entire radical. Taking the annihilator
    # of I^n preserves all extensions among finite constituents.
    finite = Matrix.hstack(*good)
    equations = Matrix.hstack(*(_flat(x * finite) for x in graded))
    original = Matrix.hstack(*map(_flat, algebra))
    dual = [(original * v).reshape(n, n).T for v in equations.nullspace()]
    rows = eye(n)
    for _ in range(n):
        product = _products(dual, rows)
        if product.cols == rows.cols:
            break
        rows = product
        if not rows.cols:
            return eye(n)
    return _kernel(rows.T)


def _commutant(space, d):
    if not space.cols:
        return eye(d * d)
    identity = eye(d)
    equations = []
    for j in range(space.cols):
        x = space[:, j].reshape(d, d)
        equations.append(kronecker_product(x, identity) -
                         kronecker_product(identity, x.T))
    return _kernel(Matrix.vstack(*equations))


def virtually_nilpotent(generators):
    """Decide virtual nilpotence of the group generated in GL_d(Q).

    Accept SymPy matrices or nested sequences with exact rational entries.
    The empty sequence generates the trivial group. Invalid input raises
    ValueError. No restriction on dimension or eigenvalue splitting is used.
    """
    matrices = [Matrix(x) for x in generators]
    if not matrices:
        return True
    d = matrices[0].rows
    for x in matrices:
        if x.shape != (d, d) or not all(a.is_Rational for a in x):
            raise ValueError("expected equal-size square exact rational matrices")
        if x.det() == 0:
            raise ValueError("expected invertible matrices")
    if d <= 1 or all(x * y == y * x for x, y in combinations(matrices, 2)):
        return True
    if ((all(x.is_upper for x in matrices) or all(x.is_lower for x in matrices))
            and all(len(set(x.diagonal())) == 1 for x in matrices)):
        return True
    adjoints = [kronecker_product(x, x.inv().T) for x in matrices]
    space = _virtual_unipotent(adjoints)
    if space.cols == d * d:
        return True
    centralizer = _commutant(space, d)
    # W is contained in its double commutant by definition. Equality and
    # finite action on W' put a finite-index subgroup in W, where its
    # conjugation action is virtually unipotent with central kernel.
    if _commutant(centralizer, d).cols != space.cols:
        return False
    return finite_action(_actions(adjoints, centralizer))

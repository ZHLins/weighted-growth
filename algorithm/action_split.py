"""Right action on reachable local row arrays modulo silent continuations."""

from dataclasses import dataclass

from sympy import Matrix, eye, zeros

if __package__:
    from .algebra_split import CentralSplit, central_split
    from .finite_action import _word_basis
else:
    from algebra_split import CentralSplit, central_split
    from finite_action import _word_basis


@dataclass(frozen=True)
class QuotientAction:
    """A row realization, with coordinates on the reachable arrays.

    For reachable X, flatten X in row-major order to a single row x.
    Then x * coordinates is its state in the quotient. Postmultiplying
    the state by actions[j] gives the state of X times generator j. The
    readout gives the quotient coordinates of X C.
    """
    split: CentralSplit
    dimension: int
    actions: tuple
    initial: Matrix
    readout: Matrix
    coordinates: Matrix


def _row(x):
    return x.reshape(1, x.rows*x.cols)


def _independent(x):
    """Keep independent original rows, in the supplied order."""
    return x.extract(x.T.rref()[1], range(x.cols))


def _observations(projection, c, reachable, words):
    """Select independent continuation functionals on the reachable span.

    A row of H reshaped as D evaluates X Y by the entrywise pairing
    of D with X Y. Equivalently pair X with D Y^T. Stack the D matrices
    to build all output coordinates at once. Independence is taken on
    the row space of reachable, not the entire ambient matrix space.
    """
    d, k = c.shape
    t = projection.rows
    stack = projection.reshape(t*k, k)

    def observe(y):
        return (stack * y.T).reshape(t, k*d).T

    selectors = zeros(k*d, 0)
    table = zeros(reachable.rows, 0)
    # The empty continuation is included first even when the supplied
    # basis of the word algebra does not contain the identity itself.
    output = observe(c)
    for j in range(len(words) + 1):
        block = output if j == 0 else observe(words[j - 1] * c)
        joined = table.row_join(reachable * block)
        pivots = joined.rref()[1]
        if len(pivots) > table.cols:
            table = joined.extract(range(reachable.rows), pivots)
            selectors = selectors.row_join(block).extract(range(k*d), pivots)
            if table.cols == reachable.rows:
                break
    return selectors, table, output


def quotient_action(gens, c, r, words=None):
    """Return the right action after removing the largest central ideal.

    Inputs are rational square generators and rectangular factors c, r.
    The product c*r must belong to their unital word algebra. If supplied,
    words must span this algebra, including its identity. For every word w
    and its matrix W the result satisfies

        initial * actions[w0] * ... * actions[wn] * readout
            = (split.projection * vec(r * W * c)).T.

    The method uses rational linear algebra on the word algebra and row
    arrays. It does not enumerate a group or the reachable points.
    """
    matrices = [Matrix(x) for x in gens]
    c, r = Matrix(c), Matrix(r)
    d, k = c.shape
    if not k and not r.rows and not r.cols:
        r = zeros(0, d)
    if not d or r.shape != (k, d) or any(x.shape != (d, d) for x in matrices):
        raise ValueError("incompatible generator and factor sizes")
    if any(v.is_Rational is not True for x in [c, r, *matrices] for v in x):
        raise ValueError("expected exact rational entries")
    if words is None:
        words = _word_basis(matrices) if matrices else [eye(d)]
    else:
        words = [Matrix(x) for x in words]
        if not words or any(x.shape != (d, d) for x in words):
            raise ValueError("expected an ambient word algebra basis")
        if any(v.is_Rational is not True for w in words for v in w):
            raise ValueError("expected exact rational entries")
    # Rows R U span an invariant space, so the projections of their
    # values R U C suffice to compute the local quotient.
    reachable = _independent(Matrix.vstack(*(_row(r * u) for u in words)))
    split = central_split((reachable[i, :].reshape(k, d) * c
                           for i in range(reachable.rows)), dim=k)
    t = split.projection.rows
    if not t or not reachable.rows:
        return QuotientAction(split, 0, tuple(zeros(0) for _ in matrices),
                              zeros(1, 0), zeros(0, t), zeros(k*d, 0))

    keys, table, output = _observations(split.projection, c, reachable, words)
    h = table.cols
    if not h:
        return QuotientAction(split, 0, tuple(zeros(0) for _ in matrices),
                              zeros(1, 0), zeros(0, t), keys)
    # The kernel is invariant since every continuation can be prefixed
    # by any generator. Choose representative rows on which the selected
    # observations give an invertible h by h matrix.
    pivots = table.T.rref()[1]
    rows = reachable.extract(pivots, range(k*d))
    inverse = table.extract(pivots, range(h)).inv()
    stack = rows.reshape(h*k, d)
    actions = tuple(inverse * ((stack * g).reshape(h, k*d) * keys)
                    for g in matrices)
    return QuotientAction(split, h, actions, _row(r) * keys,
                          inverse * (rows * output), keys)

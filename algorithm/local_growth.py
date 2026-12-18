"""Exact rational growth decision using low-rank singular generators.

This implements the criterion of FastLaw.TM.LocalCut.finite_test with a
streaming homogeneous basis. The Python code is independent of Lean.
At fixed maximum singular rank r and with commuting or absent invertible
generators, the bit cost is polynomial in the explicit input size. The
degree can still be prohibitive. Noncommuting invertible generators use
exact_growth.growth in ambient dimension, whose worst-case cost is
exponential in the cube of that dimension. No group algorithm is assumed.
"""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import lcm

if __package__:
    from .exact_growth import Word, growth, period, _independent, _law, _mul, _parse, _primitive
else:
    from exact_growth import Word, growth, period, _independent, _law, _mul, _parse, _primitive


@dataclass(frozen=True)
class LocalVerdict:
    """A negative answer gives a law violation. Indices are zero-based.

    With anchor i and witness (u,v), factor generator i as C R, padded
    to rank slots, and evaluate the rank-dimensional law at R A_u C and
    R A_v C. An empty middle word denotes the ambient identity. Without
    an anchor a witness violates the ambient law on invertible products.
    Neither form asserts that the displayed pair itself generates freely.

    rank is the maximum singular rank, or zero if there is none. degree,
    probes and checks refer only to the local test and are zero if skipped.
    """

    slow: bool
    anchor: int | None = None
    witness: tuple[Word, Word] | None = None
    rank: int = 0
    degree: int = 0
    probes: int = 0
    checks: int = 0


def _factor(a):
    """Return C and R with A = C R via pivot columns and reduced rows."""
    rows = [list(map(Fraction, row)) for row in a]
    pivots = []
    for j in range(len(a)):
        k = len(pivots)
        i = next((h for h in range(k, len(a)) if rows[h][j]), None)
        if i is None:
            continue
        rows[k], rows[i] = rows[i], rows[k]
        pivot = rows[k][j]
        rows[k] = [v / pivot for v in rows[k]]
        for h, row in enumerate(rows):
            if h != k and row[j]:
                rows[h] = [v - row[j] * u for v, u in zip(row, rows[k])]
        pivots.append(j)
    c = tuple(tuple(row[j] for j in pivots) for row in a)
    return c, tuple(tuple(row) for row in rows[:len(pivots)])


def _pad(c, rows, r):
    """Pad with zeros and clear one common denominator across all rows.

    The resulting product is a nonzero scalar multiple of the generator.
    Both sides of the law have the same degree in each argument.
    """
    extra = r - len(rows)
    den = lcm(*(x.denominator for row in rows for x in row))
    left = tuple(row + (0,) * extra for row in c)
    right = tuple(tuple(x.numerator * (den // x.denominator) for x in row)
                  for row in rows) + ((0,) * len(c),) * extra
    return left, right


def local_growth(generators) -> LocalVerdict:
    """Decide subexponential growth on the same inputs as exact_growth.growth.

    Start with the identity included in the basis. Right multiplication
    preserves the span of degree-m lifts at termination. Word lengths are
    bounded by the number of retained points, at most binom(d*d+m-1,m).
    For fixed r this number is polynomial in d. The linear map X -> R X C
    preserves homogeneity, so the same points serve every anchor.
    """
    raw = list(generators)
    if not raw or not isinstance(raw[0], (tuple, list)) or not raw[0]:
        raise ValueError("empty generator list or zero dimension")
    d = len(raw[0])
    matrices = [_parse(x, d) for x in raw]
    units, cuts = [], []
    rank = 0
    for i, a in enumerate(matrices):
        c, rows = _factor(a)
        if len(rows) == d:
            units.append(i)
        else:
            rank = max(rank, len(rows))
            # Zero padding confines rank-one slices to the (0,0) entry.
            if len(rows) >= 2:
                cuts.append((i, c, rows))

    if all(_mul(x, y) == _mul(y, x) for x, y in combinations(matrices, 2)):
        return LocalVerdict(True, rank=rank)
    if any(_mul(matrices[i], matrices[j]) != _mul(matrices[j], matrices[i])
           for i, j in combinations(units, 2)):
        result = growth(matrices[i] for i in units)
        if not result.slow:
            u, v = result.witness
            return LocalVerdict(False, None, (tuple(units[i] for i in u),
                                               tuple(units[i] for i in v)), rank)
    if not cuts:
        return LocalVerdict(True, rank=rank)

    p = period(rank)
    m = 3 * (8**rank * p // 4)
    anchors = [(i, *_pad(c, rows, rank)) for i, c, rows in cuts]
    identity = tuple(tuple(int(i == j) for j in range(d)) for i in range(d))
    queue = deque([(identity, ())])
    basis, history, seen = [], [], set()
    checks = 0
    while queue:
        x, u = queue.popleft()
        if x in seen or not any(any(row) for row in x):
            continue
        seen.add(x)
        if not _independent(basis + [x], m):
            continue
        basis.append(x)
        slices = []
        for k, (i, c, rows) in enumerate(anchors):
            z = _primitive(_mul(_mul(rows, x), c))
            slices.append(z)
            for v, prev in history:
                y = prev[k]
                for left, right, words in ((z, y, (u, v)), (y, z, (v, u))):
                    checks += 1
                    if not _law(left, right, p, 2147483647) or not _law(left, right, p):
                        return LocalVerdict(False, i, words, rank, m, len(basis), checks)
        history.append((u, slices))
        for j, a in enumerate(matrices):
            queue.append((_primitive(_mul(x, a)), u + (j,)))
    return LocalVerdict(True, rank=rank, degree=m, probes=len(basis), checks=checks)

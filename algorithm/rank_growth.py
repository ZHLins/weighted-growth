"""Exact subexponential-growth test for dense rational matrices.

Use rank_growth(matrices), or feed this module a JSON list of matrices.
The unit test uses the conjugation criterion. The non-unit test prunes
commuting local semigroups and grows one row orbit per surviving anchor.
No orbit or word-length cutoff is imposed. See the paper for bit bounds
and for an obstruction to a rank-only bound for this basis algorithm.
"""

from collections import deque
from dataclasses import dataclass, asdict
from itertools import combinations
from sympy import Matrix

if __package__:
    from .exact_growth import Word, _independent, _law, _mul, _parse, _primitive, period
    from .local_growth import _factor, _pad
    from .finite_action import _word_basis
    from .adjoint import virtually_nilpotent
else:
    from exact_growth import Word, _independent, _law, _mul, _parse, _primitive, period
    from local_growth import _factor, _pad
    from finite_action import _word_basis
    from adjoint import virtually_nilpotent


@dataclass(frozen=True)
class RankVerdict:
    """A witness is a local law failure on two middle words, not a free pair.

    All indices refer to the original list, starting at zero. If the unit
    test fails there is no word witness. 'rank' counts the maximum initial
    singular rank. 'active_rank' is the maximum after commuting deletions,
    and 'probes' counts retained rows across all processed anchors.
    """
    slow: bool
    reason: str
    rank: int
    removed: tuple[int, ...] = ()
    active_rank: int = 0
    probes: int = 0
    checks: int = 0
    anchor: int | None = None
    witness: tuple[Word, Word] | None = None


def _prune(matrices, cuts):
    """Test commutation on a basis of the current unital word algebra."""
    active = dict(matrices)
    left = dict(cuts)
    while left:
        cheap = [i for i, (_, r) in left.items() if len(r) <= 1]
        if not cheap:
            basis = _word_basis([Matrix(x) for x in active.values()])
            for i, (c, r) in left.items():
                cm, rm = Matrix(c), Matrix(r)
                slices = [rm * x * cm for x in basis]
                if all(x*y == y*x for x, y in combinations(slices, 2)):
                    cheap.append(i)
        if not cheap:
            break
        for i in cheap:
            del left[i], active[i]
    return active, left


def _observable(c, words):
    """A column basis for the span of U C over all continuation words U.

    Each word is integral. We keep original columns, so the projection
    key uses integer arithmetic even for rational inputs after rescaling.
    """
    start = Matrix(c)
    columns = Matrix.hstack(*(word * start for word in words))
    pivots = columns.rref()[1]
    if len(pivots) == start.rows:
        return None
    return tuple(tuple(int(columns[i, j]) for j in pivots) for i in range(start.rows))


def rank_growth(generators, *, project=True) -> RankVerdict:
    """Accept integers, fractions or rational strings. Set project=False for raw rows."""
    raw = list(generators)
    if not raw or not isinstance(raw[0], (tuple, list)) or not raw[0]:
        raise ValueError("expected a nonempty list and positive dimension")
    d = len(raw[0])
    matrices = {i: _parse(x, d) for i, x in enumerate(raw)}
    units, cuts = [], {}
    for i, x in matrices.items():
        c, r = _factor(x)
        if len(r) == d:
            units.append(x)
        else:
            cuts[i] = c, r
    rank = max((len(r) for c, r in cuts.values()), default=0)
    if not virtually_nilpotent(units):
        return RankVerdict(False, "unit group", rank)
    active, anchors = _prune(matrices, cuts)
    removed = tuple(i for i in cuts if i not in anchors)
    k = max((len(r) for c, r in anchors.values()), default=0)
    if not anchors:
        return RankVerdict(True, "unit group and commuting deletions", rank, removed)
    p = period(k)
    m = 3 * (8**k * p // 4)
    words = _word_basis([Matrix(x) for x in active.values()]) if project else None
    probes = checks = 0
    for i, (c, r) in anchors.items():
        c, r = _pad(c, r, k)
        obs = _observable(c, words) if words is not None else None
        queue = deque([(_primitive(r), ())])
        basis, tested, seen = [], [], set()
        while queue:
            x, u = queue.popleft()
            key = x if obs is None else _primitive(_mul(x, obs))
            if key in seen or not any(any(row) for row in key):
                continue
            seen.add(key)
            if not _independent(basis + [key], m):
                continue
            basis.append(key)
            probes += 1
            z = _primitive(_mul(x, c))
            for v, y in tested:
                for left, right, witness in ((z, y, (u, v)), (y, z, (v, u))):
                    checks += 1
                    if _mul(left, right) == _mul(right, left):
                        continue
                    if not _law(left, right, p, 2147483647) or not _law(left, right, p):
                        return RankVerdict(False, "local law", rank, removed, k,
                                           probes, checks, i, witness)
            tested.append((u, z))
            for j, a in active.items():
                queue.append((_primitive(_mul(x, a)), u + (j,)))
    return RankVerdict(True, "all local laws", rank, removed, k, probes, checks)


if __name__ == "__main__":
    import json
    import sys
    print(json.dumps(asdict(rank_growth(json.load(sys.stdin)))))

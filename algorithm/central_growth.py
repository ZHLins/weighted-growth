"""Exact growth decision via central ideals and local actions over Q.

Use central_growth(matrices) or pipe JSON to this file. The initial
linear-algebra pass has a uniform polynomial bit bound. An unresolved
list uses the previous rank test and may be expensive. Set analyze_only
to stop before the fallback. An undecided answer is then None.
"""

from collections import deque
from dataclasses import asdict, dataclass
from itertools import combinations
from fractions import Fraction

from sympy import Matrix

if __package__:
    from .action_split import quotient_action
    from .adjoint import virtually_nilpotent
    from .exact_growth import _parse, growth
    from .finite_action import finite_action, _word_basis
    from .local_growth import _factor
    from .rank_growth import rank_growth
else:
    from action_split import quotient_action
    from adjoint import virtually_nilpotent
    from exact_growth import _parse, growth
    from finite_action import finite_action, _word_basis
    from local_growth import _factor
    from rank_growth import rank_growth


@dataclass(frozen=True)
class LocalRecord:
    anchor: int
    rank: int
    algebra: int
    central_ideal: int
    split_rank: int
    silent_remainder: int
    action_dimension: int
    method: str
    quadratic_states: int = 0


@dataclass(frozen=True)
class Decision:
    slow: bool | None
    reason: str
    records: tuple[LocalRecord, ...]
    remaining: tuple[int, ...] = ()
    fallback_probes: int = 0


def _sparse(x):
    return all(sum(a != 0 for a in line) <= 1 for line in x.tolist())


def sparse_certificate(gens, c, r):
    """For all U including I, test row sparsity of R U C.

    Retain original symmetric matrices. All off-diagonal readouts are
    linear on their span. At most d(d+1)/2 independent states are kept.
    """
    d = c.rows
    todo = deque(row.T * row for row in (r[j, :] for j in range(r.rows)))
    echelon = []
    while todo:
        x = todo.popleft()
        v = [x[i, j] for i in range(d) for j in range(i, d)]
        for p, b in echelon:
            t = v[p]
            if t:
                v = [a - t*z for a, z in zip(v, b)]
        pivot = next((j for j, t in enumerate(v) if t), None)
        if pivot is None:
            continue
        echelon.append((pivot, [t / v[pivot] for t in v]))
        y = c.T * x * c
        if not y.is_diagonal():
            return False, len(echelon)
        if len(echelon) == d*(d+1)//2:
            break
        todo.extend(g.T * x * g for g in gens)
    return True, len(echelon)


def _commuting(gens):
    return all(x*y == y*x for x, y in combinations(gens, 2))


def _group(gens):
    if _commuting(gens) or all(_sparse(x) for x in gens):
        return True
    if finite_action(gens):
        return True
    return virtually_nilpotent(gens)


def _local(gens, words, index, c, r):
    k = r.rows
    if k <= 1:
        return True, LocalRecord(index, k, k, k, k, 0, 0, "rank at most one")
    result = quotient_action(gens, c, r, words)
    split = result.split

    def finish(answer, method, states=0):
        return answer, LocalRecord(index, k, len(split.algebra), len(split.ideal),
                                   split.idempotent.rank(), len(split.remainder),
                                   result.dimension, method, states)

    if not result.dimension:
        return finish(True, "central algebra")
    actions = [x for x in result.actions if not x.is_zero_matrix]
    if _commuting(actions):
        return finish(True, "commuting quotient")
    if all(_sparse(x) for x in actions):
        return finish(True, "row-sparse quotient")
    group = all(x.det() != 0 for x in actions)
    if group and split.ideal and finite_action(actions):
        return finish(True, "finite quotient")
    ok, count = sparse_certificate(gens, c, r)
    if ok:
        return finish(True, "quadratic row test", count)
    if group:
        if not split.ideal and finite_action(actions):
            return finish(True, "finite quotient", count)
        return finish(virtually_nilpotent(actions), "quotient group", count)
    return finish(None, "undecided", count)


def _rational_matrix(x):
    return [[Fraction(int(t.p), int(t.q)) for t in line] for line in x.tolist()]


def central_growth(generators, *, analyze_only=False, fallback="rank"):
    """Decide growth of a nonempty list of positive-size square matrices.

    Input entries are integers, fractions, or exact rational strings.
    Original indices are zero-based. The records are diagnostic, not
    independent proof objects. A false answer need not exhibit a free pair.
    """
    if fallback not in ("rank", "quotient"):
        raise ValueError("expected rank or quotient fallback")
    raw = list(generators)
    if not raw or not isinstance(raw[0], (tuple, list)) or not raw[0]:
        raise ValueError("expected a nonempty list and positive dimension")
    d = len(raw[0])
    original = [_parse(x, d) for x in raw]
    active = {i: Matrix(x) for i, x in enumerate(original)}
    units, factors = [], {}
    for i, x in enumerate(original):
        c, r = _factor(x)
        if len(r) == d:
            units.append(active[i])
        else:
            factors[i] = Matrix(c) if r else Matrix.zeros(d, 0), Matrix(r)
    if not _group(units):
        return Decision(False, "unit group", ())
    records = []
    while factors:
        gens = list(active.values())
        words = _word_basis(gens) if any(r.rows > 1 for c, r in factors.values()) else []
        remove = []
        for i, (c, r) in factors.items():
            answer, record = _local(gens, words, i, c, r)
            records.append(record)
            if answer is False:
                return Decision(False, "quotient group", tuple(records))
            if answer:
                remove.append(i)
        if not remove:
            break
        for i in remove:
            del factors[i], active[i]
    if not factors:
        return Decision(True, "polynomial tests", tuple(records))
    if analyze_only:
        return Decision(None, "remaining singular actions", tuple(records), tuple(factors))
    if fallback == "quotient":
        # Apply the ordinary finite matrix law on each unresolved action.
        # Recomputing here keeps the polynomial-only path free of large tables.
        probes = 0
        for c, r in factors.values():
            model = quotient_action(gens, c, r, words)
            verdict = growth([_rational_matrix(x) for x in model.actions])
            probes += verdict.retained
            if not verdict.slow:
                return Decision(False, "quotient fallback", tuple(records), tuple(factors), probes)
        return Decision(True, "quotient fallback", tuple(records), tuple(factors), probes)
    verdict = rank_growth([original[i] for i in active])
    return Decision(verdict.slow, "rank fallback", tuple(records), tuple(factors), verdict.probes)


if __name__ == "__main__":
    import json
    import sys
    print(json.dumps(asdict(central_growth(json.load(sys.stdin),
                                          analyze_only="--analyze-only" in sys.argv[1:],
                                          fallback="quotient" if "--quotient" in sys.argv[1:]
                                          else "rank"))))

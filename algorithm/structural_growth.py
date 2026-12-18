"""Local growth tests for rational matrices, including hidden coordinates.

Pass a nonempty list of equally sized square exact matrices. Set
analyze_only=True to stop at unresolved cuts. The default also runs
the earlier complete central/rank decision when necessary. Symbolic
elimination is opt-in. A negative growth decision never follows from
failure of a structural test alone.
"""
from dataclasses import asdict, dataclass
from sympy import Matrix

if __package__:
    from .central_growth import central_growth, _group, _rational_matrix
    from .exact_growth import _parse
    from .local_growth import _factor
    from .hidden_basis import hidden_basis, _early
    from .block_model import block_test
    from .projective import projective_test
else:
    from central_growth import central_growth, _group, _rational_matrix
    from exact_growth import _parse
    from local_growth import _factor
    from hidden_basis import hidden_basis, _early
    from block_model import block_test
    from projective import projective_test


@dataclass(frozen=True)
class Cut:
    anchor: int
    rank: int
    method: str
    slow: bool | None
    basis: str = ""
    sparse: bool | None = None
    forms: int = 0
    search: int = 0
    linear: int = 0
    alphabet: tuple[int, ...] = ()
    observations: tuple[tuple[int, ...], ...] = ()
    block_width: int = 0


@dataclass(frozen=True)
class Result:
    slow: bool | None
    method: str
    cuts: tuple[Cut, ...] = ()
    remaining: tuple[int, ...] = ()
    fallback: str = ""


def _inspect(active, i, c, r, cap):
    k = r.rows
    if k <= 1:
        return Cut(i, k, "rank at most one", True)
    gens = tuple(active.values())
    # A compulsory eigenbasis often decides the question before a tensor
    # is needed. Try the ratio test before a full lifted span or elimination.
    basis = _early(gens, c, r)
    if basis and basis.sparse:
        return Cut(i, k, "row certificate", True, basis.method, True, basis.states)
    model = projective_test(gens, c, r, compressed=True)
    if model.slow is None:
        block = block_test(gens, c, r)
        if block.slow:
            return Cut(i, k, block.method, True, forms=block.forms,
                       linear=block.states, block_width=block.width)
    if model.slow is None and basis is None:
        basis = hidden_basis(gens, c, r, max_symbolic_rank=cap)
    determined = basis and basis.sparse
    return Cut(i, k, "row certificate" if determined else model.method,
               True if determined else model.slow,
               basis.method if basis else "", basis.sparse if basis else None,
               basis.states if basis else 0, model.search_states, model.states,
               tuple(active), model.witnesses)


def structural_growth(generators, *, analyze_only=False, max_symbolic_rank=0):
    """Return slow=True for subexponential growth, False for a free pair.

    None means that the selected tests did not decide the input. Cap zero
    keeps only the polynomial tests in analysis mode. Cap None enables full
    algebraic row-sparsity testing. Intermediate words refer to positions
    in the recorded alphabet, which gives the original zero-based indices.
    """
    if max_symbolic_rank is not None and (
            type(max_symbolic_rank) is not int or max_symbolic_rank < 0):
        raise ValueError("expected a nonnegative symbolic rank cap or None")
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
        return Result(False, "unit group")
    records = []
    while factors:
        remove = []
        for i, (c, r) in factors.items():
            out = _inspect(active, i, c, r, max_symbolic_rank)
            records.append(out)
            if out.slow is False:
                return Result(False, "observed group", tuple(records))
            if out.slow:
                remove.append(i)
        if not remove:
            if analyze_only:
                return Result(None, "undecided", tuple(records), tuple(factors))
            ans = central_growth([_rational_matrix(x) for x in active.values()])
            return Result(ans.slow, "fallback", tuple(records), tuple(factors), ans.reason)
        for i in remove:
            del active[i], factors[i]
    return Result(True, "structural tests", tuple(records))


if __name__ == "__main__":
    import json
    import argparse
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--analyze-only", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--symbolic", action="store_true")
    mode.add_argument("--max-symbolic-rank", type=int, default=0)
    opts = parser.parse_args()
    print(json.dumps(asdict(structural_growth(
        json.load(sys.stdin), analyze_only=opts.analyze_only,
        max_symbolic_rank=None if opts.symbolic else opts.max_symbolic_rank))))

"""Scalar multiples of a matrix representation at a rational cut.

Set F(w) = R A_w C, including the empty word. A positive certificate is
an invertible H and invertible B_j in a virtually nilpotent group with
F(w) proportional to H B_w for every w. The multiplier may be zero.
A negative certificate uses a finite set of actual invertible outputs.
The growth conclusion concerns free pairs in the local outputs. Applying
it to an ambient semigroup requires a separate cut reduction.

Both span searches extend original words, never elimination residues.
Their lengths are bounded by the respective lifted dimensions. Clearing
the input denominators thus gives polynomial bit heights, as do Gaussian
elimination by the minor bounds and products of the recovered ratios.
"""

from collections import deque
from dataclasses import dataclass
from itertools import combinations

from sympy import Matrix, Rational, eye, integer_nthroot

if __package__:
    from .adjoint import virtually_nilpotent
    from .finite_action import finite_action
    from .hidden_basis import _matrix, _new_vector, _retain
else:
    from adjoint import virtually_nilpotent
    from finite_action import finite_action
    from hidden_basis import _matrix, _new_vector, _retain


Word = tuple[int, ...]


@dataclass(frozen=True)
class Verification:
    valid: bool
    states: int
    failure: Word | None = None

    def __bool__(self):
        return self.valid


@dataclass(frozen=True)
class ProjectiveResult:
    """Word indices start at zero. The empty tuple denotes the empty word.

    A True answer includes a verified model h, b. A False answer gives
    words whose invertible images generate a non-virtually-nilpotent
    group. None leaves the local decision unresolved. A failure word
    only rejects the last candidate, or exhibits a singular nonzero
    output. Counts separate the final verification from ratio searches.
    """
    slow: bool | None
    method: str
    states: int
    witnesses: tuple[Word, ...]
    h: Matrix | None = None
    b: tuple[Matrix, ...] | None = None
    failure: Word | None = None
    search_states: int = 0


def _inputs(gens, c, r):
    c, r = _matrix(c), _matrix(r)
    d, k = c.shape
    gens = tuple(_matrix(g) for g in gens)
    if d < 1 or r.shape != (k, d) or any(g.shape != (d, d) for g in gens):
        raise ValueError("incompatible input dimensions")
    return gens, c, r


def _multiple(x, y):
    """Test x = t y for some rational t, including t = 0."""
    pivot = next((i for i, t in enumerate(y) if t), None)
    if pivot is None:
        return not any(x)
    return all(a*y[pivot] == b*x[pivot] for a, b in zip(x, y))


def _verify(gens, c, r, h, b):
    # X = R A_w, Y = H B_w. Every minor (XC)_i Y_j - (XC)_j Y_i
    # is linear in vec(X) tensor vec(Y). The pivot shortcut checks all
    # minors simultaneously because Y is invertible (k = 0 is trivial).
    todo = deque([((), r, h)])
    basis = {}
    bound = c.rows * c.cols**3
    while todo:
        word, x, y = todo.popleft()
        v = {(i, j): s*t for i, s in enumerate(x) if s
             for j, t in enumerate(y) if t}
        if not _new_vector(v, basis):
            continue
        if not _multiple(x*c, y):
            return Verification(False, len(basis), word)
        if len(basis) == bound:
            break
        for j, g in enumerate(gens):
            todo.append((word + (j,), x*g, y*b[j]))
    return Verification(True, len(basis))


def verify_projective(gens, c, r, h, b):
    """Independently check all-word proportionality for a supplied model.

    This tests the identity alone. It makes no growth decision about
    the supplied matrices. Inexact entries and nonunits are rejected.
    """
    gens, c, r = _inputs(gens, c, r)
    h, b = _matrix(h), tuple(_matrix(z) for z in b)
    k = c.cols
    if len(b) != len(gens) or any(
        z.shape != (k, k) or not z.det(method="domain-ge") for z in (h,) + b
    ):
        raise ValueError("expected an invertible model and one unit per letter")
    return _verify(gens, c, r, h, b)


def _normalize(y):
    # Rescaling generators leaves the projective group unchanged.
    # The kernel consists of central scalars, so virtual nilpotence
    # is unchanged. Remove rational scales before testing finiteness.
    det = abs(y.det(method="domain-ge"))
    p, a = integer_nthroot(det.p, y.rows)
    q, b = integer_nthroot(det.q, y.rows)
    return y * Rational(q, p) if a and b else y


def _group(outputs):
    matrices = list(outputs)
    # An invertible row-monomial group is virtually abelian.
    if all(sum(bool(t) for t in row) <= 1
           for x in matrices for row in x.tolist()):
        return True
    if all(x*y == y*x for x, y in combinations(matrices, 2)):
        return True
    normalized = [_normalize(x) for x in matrices]
    return finite_action(normalized) or virtually_nilpotent(normalized)


def _scan(gens, c, r, observed, right):
    """Find every supported one-letter overlap unless a nonunit intervenes.

    For the right scan, F(u) tensor F(uj) depends linearly on the
    symmetric square of vec(R A_u). Its nonvanishing is precisely
    simultaneous nonvanishing of both outputs. The left scan uses
    vec(A_v C) instead. Each pass keeps at most dk(dk+1)/2 states.
    """
    ratios, basis = {}, {}
    todo = deque([((), r if right else c)])
    n = c.rows*c.cols
    bound = n*(n + 1)//2
    while todo:
        word, x = todo.popleft()
        if not _retain(x, basis):
            continue
        y = x*c if right else r*x
        if any(y):
            if not y.det(method="domain-ge"):
                return ratios, len(basis), word
            observed[word] = y
            for j, g in enumerate(gens):
                if j in ratios:
                    continue
                z = x*g*c if right else r*g*x
                if not any(z):
                    continue
                extended = word + (j,) if right else (j,) + word
                if not z.det(method="domain-ge"):
                    return ratios, len(basis), extended
                observed[extended] = z
                ratios[j] = y.inv()*z if right else z*y.inv()
            if len(ratios) == len(gens):
                break
        if len(basis) == bound:
            break
        for j, g in enumerate(gens):
            todo.append((word + (j,), x*g) if right else ((j,) + word, g*x))
    return ratios, len(basis), None


def _models(gens, c, r, observed, right, left):
    unit = eye(c.cols)
    if not observed:
        yield unit, (unit,)*len(gens)
        return
    # If F(empty) vanishes, derive H from a supported word. For right
    # ratios this gives F(w) B_w^-1. Left ratios give L_w^-1 F(w).
    # Identities at undetermined letters are guesses. Verification below
    # is mandatory, including when the selected word contains such letters.
    anchors = []
    if () in observed:
        anchors.append(observed[()])
    else:
        for ratios in (right, left):
            word = min(observed, key=lambda w: (sum(i not in ratios for i in w), len(w)))
            prod = unit
            for j in word:
                prod = prod*ratios.get(j, unit)
            h = (observed[word]*prod.inv() if ratios is right
                 else prod.inv()*observed[word])
            if h not in anchors:
                anchors.append(h)
    cut = c*r
    for h in anchors:
        b = []
        for j, g in enumerate(gens):
            if j in right:
                b.append(right[j])
            elif j in left:
                b.append(h.inv()*left[j]*h)
            elif any(g) and _multiple(g, cut):
                # F(u j v) = t F(u) F(v) forces B_j proportional to H
                # on taking any two supported words.
                b.append(h)
            else:
                b.append(unit)
        yield h, tuple(b)


def projective_test(gens, c, r, *, compressed=False):
    """Test a sufficient local certificate and seek actual free-pair obstructions.

    All inferred model matrices lie in the group generated by observed
    invertible F(w), including the guesses I and H. Therefore a single
    virtual-nilpotence test on that group suffices. On success any two
    nonzero local outputs are in its central scalar extension, hence
    cannot generate a free semigroup. Failure of a guessed model alone
    never yields a negative growth decision. With compressed=True use
    inverse transport instead of the full tensor verification.
    """
    gens, c, r = _inputs(gens, c, r)
    observed = {}
    right, states, failure = _scan(gens, c, r, observed, True)
    left = {}
    if failure is None and observed and len(right) < len(gens):
        left, count, failure = _scan(gens, c, r, observed, False)
        states += count
    words = tuple(observed)
    if not _group(observed.values()):
        return ProjectiveResult(False, "non-VN output group", 0, words,
                                search_states=states)
    if failure is not None:
        return ProjectiveResult(None, "singular nonzero output", 0, words,
                                failure=failure, search_states=states)
    verifier = _verify
    if compressed and c.cols:
        if __package__:
            from .block_model import compressed_verify as verifier
        else:
            from block_model import compressed_verify as verifier
    for h, b in _models(gens, c, r, observed, right, left):
        check = verifier(gens, c, r, h, b)
        if check.valid:
            method = ("zero output" if not words else
                      "projective ratios" if () in observed else
                      "projective nonempty anchor")
            return ProjectiveResult(True, method, check.states, words, h, b,
                                    search_states=states)
    return ProjectiveResult(None, "projective mismatch", check.states, words,
                            failure=check.failure, search_states=states)

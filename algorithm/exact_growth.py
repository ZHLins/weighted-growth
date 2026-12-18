"""Exact test of subexponential growth for rational square matrices (Python 3.10+).

Use growth(generators), or pipe a JSON list of matrices to this file. Entries
are integers or rational strings, for example "2/3". Fraction objects also
work in Python. The CLI is a convenience format, separate from the Lean
machine encoding and subject to Python's integer input limits. Positive
words in the result use zero-based generator indices.
A witness violates the fixed law. It need not be a free pair.

The mathematical equivalence uses FastLaw.theoremC. This implementation is
independent Python code, not extracted or verified by Lean. It uses a smaller
homogeneous lift and right extensions. There is no word-length cutoff chosen
by the caller. The worst case still needs exponential space and time in d^3,
and even a small noncommutative input may exhaust practical resources.

Bit estimate for explicit inputs of total binary size s, with a generators:
put L = 8^d p, m = 3L/4, N = binom(d^2+m-1,m). Each of at most a(N+1)
candidates is a word of length at most N+1. Before normalization a generator
can be made integral with O(s) bits per entry. Primitive representatives
have O((N+1)(s+log(d+1))) bits per entry, by expansion of actual products.
Gram entries and word comparisons need H = O(L(N+1)(s+log(d+1))) bits.
Bareiss trailing entries are bordered minors by the determinant identity,
so each has O((N+1)(H+log(N+1))) bits by Hadamard, including a constant
factor for products before exact division. There are polynomially many
integer operations in a,d,N,L, using O((N+1)^3) Bareiss updates per query.
Since p <= 2^(3d-1) and N <= binom(d^2+L,L) <= 2^(6d^3), this yields
2^O(d^3) poly(s) bit operations in the standard bit model. It does not give
a measured runtime guarantee for this Python program.
"""

from collections import deque
from dataclasses import asdict, dataclass
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import json
import re
import sys

Matrix = tuple[tuple[int, ...], ...]
Word = tuple[int, ...]


@dataclass(frozen=True)
class Verdict:
    slow: bool
    witness: tuple[Word, Word] | None
    retained: int
    candidates: int
    checks: int
    degree: int
    period: int


def period(d: int) -> int:
    """lcm of orders m with phi(m) <= d. Each relevant prime power is <= 2d."""
    if type(d) is not int or d < 1:
        raise ValueError("positive integer dimension required")
    phi = list(range(2 * d + 1))
    for p in range(2, len(phi)):
        if phi[p] == p:
            for j in range(p, len(phi), p):
                phi[j] -= phi[j] // p
    return lcm(*(m for m in range(1, len(phi)) if phi[m] <= d))


def _primitive(x: Matrix) -> Matrix:
    """One integral representative of each rational direction. Zero stays zero."""
    h = gcd(*(v for row in x for v in row))
    if not h:
        return x
    if next(v for row in x for v in row if v) < 0:
        h = -h
    return tuple(tuple(v // h for v in row) for row in x)


def _rational(v) -> Fraction:
    if type(v) not in (int, str, Fraction):
        raise ValueError("entries must be integers, fractions or rational strings")
    if isinstance(v, str) and not re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", v):
        raise ValueError("expected an integer or a fraction such as -7/12")
    return Fraction(v)


def _parse(x, d: int) -> Matrix:
    if (not isinstance(x, (tuple, list)) or len(x) != d
            or any(not isinstance(row, (tuple, list)) or len(row) != d for row in x)):
        raise ValueError("nonempty square matrices of the same dimension required")
    q = [[_rational(v) for v in row] for row in x]
    den = lcm(*(v.denominator for row in q for v in row))
    return _primitive(tuple(tuple(v.numerator * (den // v.denominator) for v in row)
                            for row in q))


def _mul(x: Matrix, y: Matrix) -> Matrix:
    columns = tuple(zip(*y))
    return tuple(tuple(sum(a * b for a, b in zip(row, col)) for col in columns)
                 for row in x)


def _law(x: Matrix, y: Matrix, p: int, modulus: int = 0) -> bool:
    """Evaluate both sides without materializing words of length 8^d p.

    The first round uses three x's and one y on each side, so the bidegree
    after all rounds is (3L/4, L/4). Rescaling either argument by a nonzero
    rational preserves the comparison. The same holds before every remaining
    phase, since at least one swap will still mix both arguments equally.
    The final two products must be compared without rescaling.
    """
    d = len(x)

    def reduce(a):
        if modulus:
            return tuple(tuple(v % modulus for v in row) for row in a)
        return _primitive(a)

    def power(a):
        z = a
        for bit in bin(p)[3:]:
            z = reduce(_mul(z, z))
            if bit == "1":
                z = reduce(_mul(z, a))
        return z

    if modulus:
        x, y = reduce(x), reduce(y)
    for _ in range(d):
        if x == y:
            return True
        t = _mul(_mul(x, y), x)
        x, y = reduce(_mul(x, t)), reduce(_mul(t, x))
    if x == y:
        return True
    x, y = power(x), power(y)
    for _ in range(d - 1):
        if x == y:
            return True
        x, y = reduce(_mul(x, y)), reduce(_mul(y, x))
    xy, yx = _mul(x, y), _mul(y, x)
    return reduce(xy) == reduce(yx) if modulus else xy == yx


def _independent(points: list[Matrix], m: int) -> bool:
    """The prefix is independent; points are distinct nonzero primitive directions."""
    n = len(points)
    # For each point, multiply linear forms killing the others one by one
    # and pad to degree m with a linear form nonzero at this point.
    if n <= m + 1:
        return True
    # The multinomial theorem gives G = V D V^t, D diagonal positive.
    vec = [sum(x, ()) for x in points]
    g = [[sum(a * b for a, b in zip(x, y)) ** m for y in vec] for x in vec]
    # Bareiss elimination. Every proper leading principal minor is positive.
    prev = 1
    for k in range(n - 1):
        pivot = g[k][k]
        if pivot <= 0:
            raise ArithmeticError("dependent prefix in Gram matrix")
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, rem = divmod(pivot * g[i][j] - g[i][k] * g[k][j], prev)
                if rem:
                    raise ArithmeticError("inexact Bareiss division")
                g[i][j] = q
        prev = pivot
    return g[-1][-1] != 0


def growth(generators) -> Verdict:
    """Decide subexponential growth for a nonempty finite list of Q-matrices.

    A degree-m lift spans all required tests on nonzero directions. To pass
    from degree m = 3L/4 to L/4, multiply a lower-degree homogeneous polynomial
    by each coordinate to power m-L/4 in turn. At a nonzero point one such
    coordinate is nonzero. The zero matrix satisfies every pair test here.

    For each generator A, X -> X A acts linearly on lifts. At completion the
    span contains every generator lift and is closed under these actions.
    Normalization only changes a lift by a scalar. At most binom(d^2+m-1,m)
    words are retained. Each has a chain of retained nonempty prefixes.
    """
    matrices = list(generators)
    if not matrices or not isinstance(matrices[0], (tuple, list)) or not matrices[0]:
        raise ValueError("empty generator list or zero dimension")
    d = len(matrices[0])
    p = period(d)
    m = 3 * (8**d * p // 4)
    unique = {}
    for i, x in enumerate(matrices):
        a = _parse(x, d)
        if any(any(row) for row in a):
            unique.setdefault(a, i)
    # Pairwise commuting generators commute on all words, including zeros.
    if all(_mul(x, y) == _mul(y, x) for x, y in combinations(unique, 2)):
        return Verdict(True, None, 0, 0, 0, m, p)
    queue = deque((x, (i,)) for x, i in unique.items())
    seen = set()
    basis = []
    words = []
    candidates = checks = 0
    while queue:
        x, u = queue.popleft()
        candidates += 1
        if x in seen or not any(any(row) for row in x):
            continue
        seen.add(x)
        if not _independent(basis + [x], m):
            continue
        # A modular mismatch certifies failure. Agreement always needs the
        # exact check. Diagonal pairs agree identically.
        for y, v in zip(basis, words):
            for a, b, r, t in ((x, y, u, v), (y, x, v, u)):
                checks += 1
                if not _law(a, b, p, 2147483647) or not _law(a, b, p):
                    return Verdict(False, (r, t), len(basis) + 1, candidates, checks, m, p)
        basis.append(x)
        words.append(u)
        for a, i in unique.items():
            queue.append((_primitive(_mul(x, a)), u + (i,)))
    return Verdict(True, None, len(basis), candidates, checks, m, p)


if __name__ == "__main__":
    try:
        print(json.dumps(asdict(growth(json.load(sys.stdin)))))
    except (TypeError, ValueError, ZeroDivisionError) as exc:
        sys.exit(f"Invalid rational matrix input: {exc}")

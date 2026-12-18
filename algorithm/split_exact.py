"""Deterministic splitting of square-free univariate polynomials over Q.

The modular step uses the Frobenius fixed space. We lift just one factor
and find a short polynomial divisible by that lift using integer LLL.
No subset recombination or probabilistic irreducibility oracle is used.
"""

from itertools import count
from math import isqrt

from sympy import Poly, QQ, ZZ


def _good_reduction(f):
    # A bad prime divides the nonzero discriminant of the monic polynomial.
    for p in count(2):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        g = f.set_modulus(p)
        if g.gcd(g.diff()).degree() == 0:
            return g, p


def _fixed_element(f, p):
    """Find a nonconstant Frobenius-fixed residue, if one exists."""
    n = f.degree()
    x = f.gen
    xp = Poly(x, x, modulus=p) ** p
    xp = xp.rem(f)
    y = Poly(1, x, modulus=p)
    rows = [[0] * n for _ in range(n)]
    for j in range(n):
        for i in range(n):
            rows[i][j] = (int(y.nth(i)) - int(i == j)) % p
        y = (y * xp).rem(f)
    # Column zero vanishes. A second free column gives a nonconstant element.
    pivots = []
    for j in range(1, n):
        k = len(pivots)
        r = next((i for i in range(k, n) if rows[i][j]), None)
        if r is None:
            coeffs = [0] * n
            coeffs[j] = 1
            for i, pivot in enumerate(pivots):
                coeffs[pivot] = -rows[i][j] % p
            return Poly.from_list(coeffs[::-1], x, modulus=p)
        rows[r], rows[k] = rows[k], rows[r]
        scale = pow(rows[k][j], -1, p)
        rows[k] = [a * scale % p for a in rows[k]]
        for i in range(n):
            if i != k and rows[i][j]:
                factor = rows[i][j]
                rows[i] = [(a - factor * b) % p for a, b in zip(rows[i], rows[k])]
        pivots.append(j)
    return None


def _one_factor(f, p):
    while f.degree() > 1:
        v = _fixed_element(f, p)
        if v is None:
            break
        for a in range(p):
            part = f.gcd(v - a)
            if 0 < part.degree() < f.degree():
                other = f.exquo(part)
                f = min((part, other), key=lambda g: g.degree())
                break
        else:
            raise ArithmeticError("Frobenius element failed to split")
    return f


def _lifts(f, g, h, p):
    """Lift coprime monic factors by doubling the p-adic precision."""
    u = h.invert(g).set_domain(ZZ)
    g, h = g.set_domain(ZZ), h.set_domain(ZZ)
    m = p
    while True:
        yield g, m
        error = (f - g * h).exquo_ground(m).trunc(m)
        dg = (u * error).rem(g, auto=False).trunc(m)
        dh = (error - h * dg).quo(g, auto=False).trunc(m)
        g, h = g + m * dg, h + m * dh
        m *= m
        # u h = 1 modulo the previous modulus and g. Newton's step
        # squares the error even after the factors have been updated.
        u = (u * (2 - u * h)).rem(g, auto=False).trunc(m)


def _short_vector(n, g, m):
    """First vector of a 3/4-LLL basis of polynomials divisible by g mod m.

    Rows are coefficient lists in ascending order. The input basis is
    lower triangular, with Gram-Schmidt vectors m e_j or e_j. Store the
    leading Gram determinants D[j] and the integers L[i][j] = mu[i,j] D[j]
    to avoid all rational rounding. D[-1] is the empty determinant.
    """
    r = g.degree()
    coeffs = [int(c) for c in reversed(g.all_coeffs())]
    rows = [[0] * n for _ in range(n)]
    for i in range(r):
        rows[i][i] = m
    for i in range(r, n):
        rows[i][i-r:i+1] = coeffs
    D = [m ** (2 * min(j + 1, r)) for j in range(n)] + [1]
    L = [[row[j] * D[j] // rows[j][j] for j in range(i)]
         for i, row in enumerate(rows)]
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = (2 * L[k][j] + D[j]) // (2 * D[j])
            if q:
                rows[k] = [x - q * y for x, y in zip(rows[k], rows[j])]
                for i in range(j):
                    L[k][i] -= q * L[j][i]
                L[k][j] -= q * D[j]
        pivot = L[k][k-1]
        num = D[k] * D[k-2] + pivot * pivot
        if 4 * num >= 3 * D[k-1] ** 2:
            k += 1
            continue
        # Adjacent swap, keeping the scaled Gram-Schmidt data exact.
        rows[k], rows[k-1] = rows[k-1], rows[k]
        L[k][:k-1], L[k-1][:] = L[k-1][:], L[k][:k-1]
        for i in range(k + 1, n):
            a, b = L[i][k-1], L[i][k]
            L[i][k-1] = (pivot * a + D[k-2] * b) // D[k-1]
            L[i][k] = (D[k] * a - pivot * b) // D[k-1]
        D[k-1] = num // D[k-1]
        k = max(1, k - 1)
    return Poly.from_list(rows[0][::-1], g.gen, domain=ZZ)


def _proper_factor(f):
    n = f.degree()
    if n <= 1:
        return None
    if not f.TC():
        return Poly(f.gen, f.gen, domain=ZZ)
    mod_f, p = _good_reduction(f)
    part = _one_factor(mod_f, p)
    if part.degree() == n:
        return None
    height = sum(abs(int(c)) for c in f.all_coeffs())
    # A proper monic divisor has Euclidean norm <= 2^n height.
    # If one contains part mod p, the LLL output has norm <= 4^n height.
    # The bound below dominates the absolute resultant with f.
    bound = (4 ** n * height ** 2) ** n
    for g, m in _lifts(f, part, mod_f.exquo(part), p):
        if m <= bound and m.bit_length() < 8:
            continue
        v = _short_vector(n, g, m)
        divisor = f.gcd(v)
        if divisor.degree() > 0:
            return divisor
        if m > bound:
            return None


def split_squarefree(poly):
    """Return monic irreducible factors of a nonzero square-free Q polynomial."""
    if not isinstance(poly, Poly) or len(poly.gens) != 1 or poly.is_zero:
        raise ValueError("expected a nonzero univariate polynomial")
    poly = poly.set_domain(QQ).monic()
    if poly.degree() == 0:
        return []
    if poly.gcd(poly.diff()).degree() != 0:
        raise ValueError("expected a square-free polynomial")
    # Scale x to y = denominator * x to keep all factors monic integral.
    denominator = int(poly.clear_denoms()[0])
    coeffs = [c * denominator ** i for i, c in enumerate(poly.all_coeffs())]
    pending = [Poly.from_list(coeffs, poly.gen, domain=ZZ)]
    result = []
    while pending:
        f = pending.pop()
        part = _proper_factor(f)
        if part is None:
            coeffs = [c / denominator ** i for i, c in enumerate(f.all_coeffs())]
            result.append(Poly.from_list(coeffs, poly.gen, domain=QQ))
        else:
            pending.extend((part, f.exquo(part)))
    return result

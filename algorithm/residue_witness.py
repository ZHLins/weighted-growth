"""Check a proposed failure of the rational growth identity, using a small modulus.

Each generator is a register. Each subsequent [i,j] appends the product of
two earlier registers. The final two indices select the substitutions.
A modular disagreement certifies exponential growth. Agreement is inconclusive.
This independent Python utility implements the mathematical check. It is
neither a full decision procedure nor code extracted from Lean.
"""
import json
from math import prod
import sys

if __package__:
    from .exact_growth import _rational, period
else:
    from exact_growth import _rational, period


def _reduced(A, d, q):
    if not isinstance(A, (list, tuple)) or len(A) != d or any(
            not isinstance(row, (list, tuple)) or len(row) != d for row in A):
        raise ValueError("expected square matrices of one size")
    vals = [_rational(v) for row in A for v in row]
    denominator = prod(v.denominator for v in vals)
    # Divide in the integers, even if the denominator is a zero divisor mod q.
    entries = [v.numerator * (denominator // v.denominator) % q for v in vals]
    return tuple(tuple(entries[i:i+d]) for i in range(0, d*d, d))


def check(generators, modulus, products, pair):
    """Return the first disagreeing [row,col,left,right], or None."""
    if type(modulus) is not int or modulus < 2:
        raise ValueError("the modulus must be an integer >= 2")
    if not isinstance(generators, (list, tuple)) or not generators or not isinstance(
            generators[0], (list, tuple)) or not generators[0]:
        raise ValueError("expected nonempty generators in positive dimension")
    if not isinstance(products, (list, tuple)):
        raise ValueError("expected a product list")
    d, q = len(generators[0]), modulus
    slots = [_reduced(A, d, q) for A in generators]

    def get(indices):
        if not isinstance(indices, (list, tuple)) or len(indices) != 2 or any(
                type(j) is not int or not 0 <= j < len(slots) for j in indices):
            raise ValueError("two existing zero-based register indices required")
        return slots[indices[0]], slots[indices[1]]

    def mul(X, Y):
        columns = tuple(zip(*Y))
        return tuple(tuple(sum(a*b for a, b in zip(row, col)) % q
                           for col in columns) for row in X)

    for indices in products:
        slots.append(mul(*get(indices)))
    x, y = get(pair)
    for _ in range(d):
        z = mul(mul(x, y), x)
        x, y = mul(x, z), mul(z, x)
    a = b = tuple(tuple(int(i == j) for j in range(d)) for i in range(d))
    p = period(d)
    while p:
        if p & 1:
            a, b = mul(a, x), mul(b, y)
        x, y = mul(x, x), mul(y, y)
        p >>= 1
    for _ in range(d):
        a, b = mul(a, b), mul(b, a)
    for i in range(d):
        for j in range(d):
            if a[i][j] != b[i][j]:
                return [i, j, a[i][j], b[i][j]]
    return None


if __name__ == "__main__":
    try:
        difference = check(**json.load(sys.stdin))
    except (TypeError, ValueError, ZeroDivisionError) as exc:
        sys.exit(f"invalid input: {exc}")
    print(json.dumps(dict(status="exponential" if difference else "inconclusive",
                          difference=difference)))

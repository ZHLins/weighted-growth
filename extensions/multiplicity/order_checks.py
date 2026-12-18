"""Search the ordered coprime splits used for the Lean certificates.

The reported sums are attained by the displayed witnesses. The lower
bounds do not require that these witnesses be maximal. Python 3.10+.
"""
from itertools import product
import json
from math import gcd


def search(d):
    if d < 2:
        raise ValueError("dimension must be at least two")
    # A positive weight forces both totients to be at most d - 1.
    # For positive a, a <= 2 phi(a)^2.
    end = 2 * (d - 1)**2
    phi = list(range(end + 1))
    for p in range(2, end + 1):
        if phi[p] == p:
            for j in range(p, end + 1, p):
                phi[j] -= phi[j] // p
    factors = [a for a in range(1, end + 1) if phi[a] < d]
    best = {}
    for m, n in product(factors, repeat=2):
        k = (d - phi[n]) // phi[m]
        if k <= 0 or gcd(m, n) != 1:
            continue
        if k > best.get(m*n, (0,))[0]:
            best[m*n] = (k, m, n)
    rows = []
    for t, (k, m, n) in sorted(best.items()):
        assert m*n == t and gcd(m, n) == 1 and k > 0
        assert k*phi[m] + phi[n] <= d < (k+1)*phi[m] + phi[n]
        totient = phi[m]*phi[n]
        if d <= 10:
            assert totient == sum(gcd(t, a) == 1 for a in range(1, t+1))
        rows.append(dict(order=t, m=m, n=n, weight=k, totient=totient))
    total = sum(r["totient"]*r["weight"] for r in rows)
    return dict(d=d, weighted_sum=total, length_bound=2*total+4*(d-1), splits=rows)


if __name__ == "__main__":
    tables = [search(d) for d in (2, 3, 4, 5, 6, 10)]
    assert [r["weighted_sum"] for r in tables] == [2, 10, 22, 42, 98, 682]
    print(json.dumps(tables, indent=2))

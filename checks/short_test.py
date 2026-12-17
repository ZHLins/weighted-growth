"""Finite regression of the length-two test against the 10D lift. No external dependencies."""
from itertools import combinations, product
from math import gcd

def lift(family):
    # Build a basis of squares of matrix entries and pairwise cross terms.
    # Each new representative is expanded once by right multiplication.
    letters = [g for g in family if active(g)]
    stack = list(letters)
    reps = []
    basis = {}
    while stack:
        m = stack.pop()
        row = [a*b for j, a in enumerate(m) for b in m[j:]]
        for j in sorted(basis):
            if row[j] != 0:
                p = basis[j]
                row = [p[j]*a-row[j]*b for a, b in zip(row, p)]
                scale = gcd(*row)
                if scale:
                    row = [a//scale for a in row]
        if any(row):
            first = next(j for j, a in enumerate(row) if a)
            basis[first] = row
            q = multiply(m, m)
            if any(multiply(q, t) != multiply(t, q) for t in reps):
                return False
            reps.append(q)
            stack.extend(multiply(m, g) for g in letters)
    return True


def multiply(a, b):
    return tuple(sum(a[2*i+k] * b[2*k+j] for k in range(2)) for i in range(2) for j in range(2))


def square_test(words):
    squares = [multiply(a, a) for a in words]
    return all(multiply(p, q) == multiply(q, p) for p, q in combinations(squares, 2))


def active(x):
    a, b, c, d = x
    return a*d != b*c


def check(family):
    generators = [x for x in family if active(x)]
    expanded = generators + [multiply(x, y) for x, y in product(generators, repeat=2)]
    out = square_test(expanded)
    if out != lift(family):
        raise AssertionError(family)
    return out, (not out and square_test(generators))


if __name__ == "__main__":
    matrices = list(product((-1, 0, 1), repeat=4))
    for size, alphabet in ((2, matrices), (3, list(filter(active, matrices)))):
        total = passed = missed = 0
        for trial in combinations(alphabet, size):
            ok, miss = check(trial)
            total += 1
            passed += ok
            missed += miss
        print(f"size={size} alphabet={len(alphabet)} total={total} pass={passed} length_one_false_accept={missed} mismatches=0")
    print("two-generator example", check(((1,1,0,1), (0,1,1,0))))

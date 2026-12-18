"""Reproducible comparisons and dimension traces. No sampling lower bound is inferred."""
import json
from itertools import combinations, combinations_with_replacement, product
from random import Random

from sympy import Matrix, eye

if __package__:
    from .central_growth import central_growth, sparse_certificate
    from .test_central_growth import signs, reset
else:
    from central_growth import central_growth, sparse_certificate
    from test_central_growth import signs, reset


def short_test(pair):
    units = [Matrix(x) for x in pair if Matrix(x).det()]
    short = units + [x*y for x in units for y in units]
    return all(a*b == b*a for a, b in combinations([x*x for x in short], 2))


def main():
    binary = [(u[:2], u[2:]) for u in product((0, 1), repeat=4)]
    count = 0
    for pair in combinations_with_replacement(binary, 2):
        result = central_growth(pair, analyze_only=True)
        assert result.slow == short_test(pair)
        count += 1
    rng = Random(35091)
    tests = 0
    for d in range(2, 7):
        for _ in range(12):
            matrices = []
            for j in range(3):
                g = [[0]*d for i in range(d)]
                for row in g:
                    row[rng.randrange(d)] = rng.randrange(-4, 5)
                matrices.append(Matrix(g))
            ok, n = sparse_certificate(matrices, eye(d), eye(d))
            assert ok and n <= d*(d+1)//2
            # One nonsparse initial row forces rejection already at the empty word.
            r = eye(d)
            r[0, 1] = 2
            assert not sparse_certificate(matrices, eye(d), r)[0]
            tests += 2
    traces = []
    for name, build in [('invisible', lambda n: signs(n, False)),
                        ('visible', signs), ('reset', reset)]:
        for n in (1, 2, 4, 8):
            data = build(n)
            decision = central_growth(data, analyze_only=True)
            assert decision.slow is True and len(decision.records) == 1
            row, = decision.records
            assert row.action_dimension == 4 if name != 'reset' else row.central_ideal == 0
            traces.append(dict(family=name, signs=n, d=len(data[0]), **row.__dict__))
    print(json.dumps(dict(binary_pairs=count, quadratic_checks=tests, actions=traces), indent=2))


if __name__ == '__main__':
    main()

"""Run with python -B -m unittest -v test_exact_growth from this directory."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, gcd, lcm, prod
import unittest

if __package__:
    from .exact_growth import growth, period, _independent, _law, _mul, _parse
else:
    from exact_growth import growth, period, _independent, _law, _mul, _parse


def direct(x, y):
    """Independent evaluation of the two words, with no projective reductions."""
    d = len(x)
    p = period(d)
    for _ in range(d):
        x2 = _mul(x, x)
        x, y = _mul(_mul(x2, y), x), _mul(_mul(x, y), x2)
    a, b = x, y
    for _ in range(p - 1):
        x, y = _mul(x, a), _mul(y, b)
    for _ in range(d):
        x, y = _mul(x, y), _mul(y, x)
    return x == y


def direct_rank(points, m):
    """Explicit monomials and rational row reduction for tiny test instances."""
    rows = []
    for x in points:
        v = sum(x, ())
        rows.append([Fraction(prod(v[i] for i in indices))
                     for indices in combinations_with_replacement(range(len(v)), m)])
    pivots = {}
    for row in rows:
        for i, v in enumerate(row):
            if v and i in pivots:
                row[:] = [a - v * b for a, b in zip(row, pivots[i])]
            elif v:
                pivots[i] = [a / v for a in row]
                break
    return len(pivots)


X = ((1, 1), (0, 1))
Y = ((1, 0), (1, 1))
R = ((0, 1), (1, 0))
D = ((1, 0), (0, -1))


class TestGrowth(unittest.TestCase):
    def test_period(self):
        for d in (1, 2, 3, 4, 6, 8, 10):
            orders = [j for j in range(1, 2 * d**2 + 1)
                      if sum(gcd(i, j) == 1 for i in range(1, j + 1)) <= d]
            self.assertEqual(period(d), lcm(*orders))

    def test_degree_and_length(self):
        for d in (1, 2, 3):
            a, b = "x", "y"
            for _ in range(d):
                a, b = a+a+b+a, a+b+a+a
            a, b = a * period(d), b * period(d)
            for _ in range(d):
                a, b = a+b, b+a
            length = 8**d * period(d)
            self.assertNotEqual(a, b)
            for side in (a, b):
                self.assertEqual((side.count("x"), side.count("y")),
                                 (3 * length // 4, length // 4))

    def test_bareiss_vs_explicit(self):
        for m in (1, 2, 3, 4):
            on_line = [((1, j), (0, 0)) for j in range(m + 2)]
            off_line = ((-1, 0), (0, 1))
            for points in (on_line[:m+1], on_line, on_line[:-1] + [off_line]):
                self.assertEqual(_independent(points, m), direct_rank(points, m) == len(points))

    def test_scalars_and_zeros(self):
        self.assertTrue(growth([[[0]], [[Fraction(2, 3)]], [["-5/6"]]]).slow)
        self.assertTrue(growth([[[0, 0], [0, 0]]]).slow)
        self.assertTrue(growth([X, _mul(X, X)]).slow)

    def test_rational_rescaling(self):
        a = (("-5/12", Fraction(-5, 12)), (0, "-5/12"))
        b = (("3/19", 0), ("3/19", Fraction(3, 19)))
        self.assertEqual(_parse(a, 2), X)
        self.assertFalse(growth([a, b]).slow)
        # Scaling a matrix differently in each row would change this input.
        self.assertEqual(_parse([["1/2", "1/3"], ["1/5", 0]], 2), ((15, 10), (6, 0)))

    def test_exact_fallback(self):
        # These coincide modulo the filter modulus but fail the identity.
        z = ((1, 1), (2147483647, 1))
        self.assertTrue(_law(X, z, period(2), 2147483647))
        self.assertFalse(direct(X, z))
        self.assertFalse(growth([X, z]).slow)

    def test_evaluation(self):
        for a, b in ((X, Y), (R, D), (((2, -3), (0, 0)), X), (D, Y)):
            self.assertEqual(_law(a, b, period(2)), direct(a, b))

    def test_noncommuting_infinite_with_finite_directions(self):
        # The square of -3R is 9I. All powers of 9I are distinct.
        r = growth([R, D, ((0, -3), (-3, 0))])
        self.assertTrue(r.slow)
        self.assertIsNone(r.witness)
        self.assertEqual((r.retained, r.candidates, r.checks), (4, 10, 12))

    def test_three_dimensions(self):
        a = ((1, 0, 0), (0, 1, 0), (0, 0, 0))
        b = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
        r = growth([a, b])
        self.assertTrue(r.slow)
        self.assertEqual(r.retained, 21)
        self.assertLessEqual(r.retained, comb(9 + r.degree - 1, 8))
        self.assertEqual(r.candidates, 2 * (1 + r.retained))

    def test_singular_witness_requires_products(self):
        # Three square-zero generators. Products AC and BC contain the two
        # unipotent matrices X and Y on the upper diagonal block.
        a = ((0, 0, 1, 1), (0, 0, 0, 1), (0, 0, 0, 0), (0, 0, 0, 0))
        b = ((0, 0, 1, 0), (0, 0, 1, 1), (0, 0, 0, 0), (0, 0, 0, 0))
        c = ((0, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0))
        r = growth([a, b, c])
        self.assertFalse(r.slow)
        self.assertEqual(r.witness, ((1, 2), (0, 2)))
        self.assertFalse(_law(_mul(b, c), _mul(a, c), r.period, 2147483647))

    def test_large_ambient_dimension(self):
        d = 12
        def unit(i, j):
            return tuple(tuple(int((r, s) == (i, j)) for s in range(d)) for r in range(d))
        r = growth([unit(0, 1), unit(1, 0)])
        self.assertTrue(r.slow)
        self.assertEqual(r.retained, 4)

    def test_invalid(self):
        for bad in ([], [[]], [[[1, 0]]], [X, [[0]]], [[[0.5]]], [[[True]]],
                    [[["one"]]], [[["1/0"]]], [[["1e100"]]], ["1"], [["1"]]):
            with self.assertRaises((ValueError, ZeroDivisionError)):
                growth(bad)


if __name__ == "__main__":
    unittest.main()

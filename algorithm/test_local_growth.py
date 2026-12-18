"""Run python -B -m unittest -v test_local_growth from this directory."""

from fractions import Fraction
import unittest

if __package__:
    from .exact_growth import _mul, _parse, period
    from .local_growth import _factor, _pad, local_growth
else:
    from exact_growth import _mul, _parse, period
    from local_growth import _factor, _pad, local_growth


def _eye(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def _word(matrices, w):
    x = _eye(len(matrices[0]))
    for i in w:
        x = _mul(x, matrices[i])
    return x


def _direct(x, y):
    """Independent law evaluation with neither modular nor scalar shortcuts."""
    d = len(x)
    for _ in range(d):
        t = _mul(_mul(x, y), x)
        x, y = _mul(x, t), _mul(t, x)
    a, b = x, y
    for _ in range(period(d) - 1):
        x, y = _mul(x, a), _mul(y, b)
    for _ in range(d):
        x, y = _mul(x, y), _mul(y, x)
    return x == y


class LocalTests(unittest.TestCase):
    def test_exact_factorization(self):
        a = ((0, 2, 1), (3, 1, 1), (6, 4, 3))
        c, rows = _factor(a)
        self.assertEqual(len(rows), 2)
        self.assertEqual(_mul(c, rows), a)
        self.assertTrue(any(v.denominator > 1 for row in rows for v in row))
        c, rows = _pad(c, rows, 3)
        self.assertEqual(_mul(c, rows), tuple(tuple(6 * v for v in row) for row in a))

    def test_padded_free(self):
        generators = [[[1, 1, 0], [0, 1, 0], [0, 0, 0]],
                      [["1/3", 0, 0], [Fraction(1, 3), "1/3", 0], [0, 0, 0]]]
        result = local_growth(generators)
        self.assertFalse(result.slow)
        self.assertEqual(result.rank, 2)
        self.assertIsNotNone(result.anchor)
        matrices = [_parse(x, 3) for x in generators]
        c, rows = _factor(matrices[result.anchor])
        pair = [_mul(_mul(rows, _word(matrices, w)), c) for w in result.witness]
        self.assertFalse(_direct(*pair))

    def test_invertible_branch_reindexes(self):
        matrices = [((0, 0), (0, 0)), ((1, 1), (0, 1)), ((1, 0), (1, 1))]
        result = local_growth(matrices)
        self.assertFalse(result.slow)
        self.assertIsNone(result.anchor)
        self.assertFalse(_direct(*(_word(matrices, w) for w in result.witness)))

    def test_rank_one_and_zero(self):
        self.assertTrue(local_growth([[[0]]]).slow)
        result = local_growth([((1, 1), (0, 0)), ((0, 0), (1, 2))])
        self.assertTrue(result.slow)
        self.assertEqual((result.rank, result.probes), (1, 0))

    def test_commuting_invertibles_and_singular_projection(self):
        projection = ((1, 0, 0), (0, 1, 0), (0, 0, 0))
        swap = ((1, 0, 0), (0, 0, 1), (0, 1, 0))
        result = local_growth([projection, _eye(3), swap])
        self.assertTrue(result.slow)
        self.assertGreater(result.checks, 0)
        self.assertIsNone(result.witness)

    def test_mixed_ranks(self):
        a = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
        b = ((1, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 0), (0, 0, 0, 0))
        result = local_growth([a, b])
        self.assertTrue(result.slow)
        self.assertEqual(result.rank, 3)
        self.assertGreater(result.checks, 0)
        self.assertEqual(local_growth([a, _eye(4)]).probes, 0)

    def test_invalid(self):
        for bad in ([], [[]], [[[True]]], [[[1]], [[0, 1]]], [[["1/0"]]], [[[1.0]]]):
            with self.subTest(bad=bad), self.assertRaises((ValueError, ZeroDivisionError)):
                local_growth(bad)


if __name__ == "__main__":
    unittest.main()

"""Regression examples for the combined rational decision procedure."""
import unittest
from unittest.mock import patch
from fractions import Fraction

if __package__:
    from . import rank_growth as rg
    from .test_local_growth import _word, _direct
else:
    import rank_growth as rg
    from test_local_growth import _word, _direct


def diagonal(*values):
    return tuple(tuple(x * int(i == j) for j in range(len(values)))
                 for i, x in enumerate(values))


class RankTests(unittest.TestCase):
    def test_domain(self):
        for matrices in ([], [[]], [[[1]], [[1, 2]]], [[[1.0]]]):
            with self.assertRaises(ValueError):
                rg.rank_growth(matrices)
        self.assertTrue(rg.rank_growth([[[0]], [["2/3"]]]).slow)

    def test_unit_obstruction(self):
        a = ((1, 1), (0, 1))
        b = ((1, 0), (1, 1))
        answer = rg.rank_growth([diagonal(1, 0), a, b])
        self.assertFalse(answer.slow)
        self.assertEqual(answer.reason, "unit group")
        self.assertIsNone(answer.witness)

    def test_noncommuting_units_and_row_search(self):
        # Dihedral group on the first two coordinates, fixing the third.
        x = diagonal(-1, 1, 1)
        y = ((0, 1, 0), (1, 0, 0), (0, 0, 1))
        result = rg.rank_growth([x, y, diagonal(1, 1, 0)])
        self.assertTrue(result.slow)
        self.assertEqual((result.probes, result.checks), (4, 12))

    def test_large_rank_commuting_slices(self):
        n = 11
        a = diagonal(*([1] * (n-1) + [0]))
        b = tuple(tuple(int(i == j or (i == 0 and j == n-1))
                        for j in range(n)) for i in range(n))
        self.assertNotEqual(rg._mul(a, b), rg._mul(b, a))
        with patch.object(rg, "period", side_effect=AssertionError):
            answer = rg.rank_growth([a, b])
        self.assertTrue(answer.slow)
        self.assertEqual((answer.removed, answer.rank), ((0,), n-1))

    def test_local_witness_with_deleted_letter(self):
        a = ((1, 1, 0), (0, 1, 0), (0, 0, 0))
        b = (("1/3", 0, 0), (Fraction(1, 3), "1/3", 0), (0, 0, 0))
        data = [diagonal(0, 0, 1), a, b]
        result = rg.rank_growth(data)
        self.assertFalse(result.slow)
        self.assertEqual(result.removed, (0,))
        self.assertEqual(result.active_rank, 2)
        self.assertIn(result.anchor, (1, 2))
        matrices = [rg._parse(x, 3) for x in data]
        c, rows = rg._factor(matrices[result.anchor])
        pair = [rg._mul(rg._mul(rows, _word(matrices, w)), c) for w in result.witness]
        self.assertFalse(_direct(*pair))
        self.assertTrue(all(0 not in word for word in result.witness))

    def test_sign_family(self):
        # One sign and a nonabelian finite block, both cuts and units present.
        a = ((1, 0, 1), (0, 1, 0), (0, 0, 0))
        data = [a, diagonal(1, 1, -1), diagonal(-1, 1, 1),
                ((0, 1, 0), (1, 0, 0), (0, 0, 1))]
        verdict = rg.rank_growth(data)
        self.assertTrue(verdict.slow)
        raw = rg.rank_growth(data, project=False)
        self.assertTrue(raw.slow)
        self.assertEqual((verdict.probes, raw.probes), (4, 16))
        self.assertEqual(verdict.removed, ())

    def test_visible_signs(self):
        a = ((1, 0, 1), (0, 1, 0), (1, 0, 1))
        data = [a, diagonal(1, 1, -1), diagonal(-1, 1, 1),
                ((0, 1, 0), (1, 0, 0), (0, 0, 1))]
        c, _ = rg._factor(a)
        self.assertIsNone(rg._observable(c, [rg.Matrix(x) for x in
                            (diagonal(1, 1, 1), data[1])]))

    def test_two_surviving_anchors(self):
        x = diagonal(-1, 1, 0)
        y = ((0, 1, 0), (1, 0, 0), (0, 0, 0))
        ans = rg.rank_growth([x, y])
        self.assertTrue(ans.slow)
        self.assertEqual((ans.removed, ans.probes), ((), 8))

    def test_multiple_rounds(self):
        a = diagonal(1, 1, 0)
        b = ((0, 1, 0), (1, 0, 0), (0, 0, 0))
        c = ((1, 1, 0), (0, 0, 0), (0, 0, 0))
        result = rg.rank_growth([a, b, c])
        self.assertTrue(result.slow)
        self.assertEqual(result.removed, (0, 1, 2))


if __name__ == "__main__":
    unittest.main()

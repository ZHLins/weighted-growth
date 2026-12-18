"""Checks for slicing, decision polarity and the fallback."""
from unittest import TestCase
from sympy import Matrix, eye, diag, zeros

if __package__:
    from .structural_growth import structural_growth
    from .check_structural import coupled, raw, hidden
    from .central_growth import central_growth
else:
    from structural_growth import structural_growth
    from check_structural import coupled, raw, hidden
    from central_growth import central_growth


class StructuralTests(TestCase):
    def test_parser(self):
        for value in ([], [[]], [[[0.5]]], [[[1, 2]]]):
            with self.assertRaises(ValueError):
                structural_growth(value)
        with self.assertRaises(ValueError):
            structural_growth([[[1]]], max_symbolic_rank=-1)

    def test_low_rank(self):
        self.assertTrue(structural_growth([[[0]]]).slow)
        self.assertTrue(structural_growth(raw([eye(2), zeros(2), diag(1, 0)])).slow)
        self.assertTrue(structural_growth(raw([eye(3)])).slow)

    def test_basis_and_deletion(self):
        for k in (2, 3):
            answer = structural_growth(raw(hidden(k)[0]), analyze_only=True)
            self.assertTrue(answer.slow)
            self.assertEqual(answer.cuts[0].basis, "separating spectrum")

    def test_projective(self):
        answer = structural_growth(raw(coupled(3, 2)[0]), analyze_only=True)
        self.assertTrue(answer.slow)
        self.assertEqual(answer.cuts[0].method, "projective ratios")
        self.assertLessEqual(answer.cuts[0].linear, 27)

    def test_block(self):
        answer = structural_growth(raw(coupled(2, 0, 2)[0]), analyze_only=True)
        self.assertTrue(answer.slow)
        self.assertEqual(answer.cuts[0].block_width, 2)

    def test_negative(self):
        u = Matrix([[1, 2], [0, 1]])
        self.assertFalse(structural_growth(raw([u, u.T])).slow)
        answer = structural_growth(raw([diag(x, 0) for x in (u, u.T)]), analyze_only=True)
        self.assertIs(answer.slow, False)
        self.assertEqual(answer.method, "observed group")

    def test_no_false_negative(self):
        # Single singular Jordan chain. Its local compression is nilpotent.
        j = Matrix([[0, 1, 0], [0, 0, 1], [0, 0, 0]])
        p = eye(3)+Matrix.ones(3, 3)
        y = p*j*p.inv()
        data = raw([y])
        self.assertTrue(structural_growth(data).slow)
        self.assertTrue(structural_growth(data, max_symbolic_rank=None).slow)
        self.assertEqual(structural_growth(data).slow, central_growth(data).slow)

    def test_genuinely_undecided(self):
        u = Matrix([[1, 1], [0, 1]])
        data = raw([diag(u, Matrix([[0, 1], [0, 0]]))])
        self.assertIsNone(structural_growth(data, analyze_only=True).slow)
        self.assertTrue(structural_growth(data).slow)

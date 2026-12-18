"""Regression checks for the exact finiteness algorithm."""

import unittest

from sympy import Matrix, Rational, diag, eye, sqrt, zeros

if __package__:
    from .finite_action import (
        _denominator_bound, _positive_form, _stable_lattice, _word_basis, finite_action,
    )
else:
    from finite_action import (
        _denominator_bound, _positive_form, _stable_lattice, _word_basis, finite_action,
    )


class FinitenessTests(unittest.TestCase):
    def test_empty_identity_and_zero_dimensional(self):
        self.assertIs(finite_action([]), True)
        self.assertIs(finite_action([], dim=12), True)
        self.assertIs(finite_action([eye(0)]), True)
        self.assertIs(finite_action([eye(3), eye(3)], 3), True)
        self.assertIs(finite_action([Matrix([[-1]])]), True)
        self.assertIs(finite_action([Matrix([[2]])]), False)

    def test_invalid_inputs(self):
        for matrices, dim in [
            ([], -1), ([eye(2)], 3), ([eye(1), eye(2)], None),
            ([zeros(2)], None), ([zeros(2, 1)], None),
            ([Matrix([[0.5]])], None), ([Matrix([[sqrt(2)]])], None),
        ]:
            with self.subTest(matrices=matrices, dim=dim):
                with self.assertRaises(ValueError):
                    finite_action(matrices, dim)

    def test_integral_with_nonstandard_positive_form(self):
        a = Matrix([[0, -1], [1, -1]])
        b = Matrix([[0, 1], [1, 0]])
        self.assertEqual(a**3, eye(2))
        self.assertEqual(b * a * b, a**2)
        self.assertIs(finite_action([a, b]), True)

    def test_unipotent_and_hyperbolic(self):
        self.assertIs(finite_action([Matrix([[1, 1], [0, 1]])]), False)
        self.assertIs(finite_action([Matrix([[2, 1], [1, 1]])]), False)
        self.assertIs(finite_action([diag(2, Rational(1, 2))]), False)

    def test_involutions_generating_unipotent(self):
        a = diag(1, -1)
        b = Matrix([[1, 1], [0, -1]])
        self.assertEqual(a**2, b**2)
        self.assertEqual(b**2, eye(2))
        self.assertIs(finite_action([a, b]), False)

    def test_rational_rotation_infinite_by_nonintegral_trace(self):
        t = Matrix([[3, -4], [4, 3]]) / 5
        self.assertEqual(t.T * t, eye(2))
        self.assertTrue(_positive_form([t]))
        self.assertIs(finite_action([t]), False)
        # 25 t and 25 t^2 are integral, but 25 t^3 has denominator 5.
        self.assertFalse(_stable_lattice([t], 25))

    def test_orthogonal_involutions_generating_infinite_group(self):
        a = diag(1, -1)
        b = Matrix([[3, 4], [4, -3]]) / 5
        self.assertEqual(b**2, eye(2))
        self.assertEqual((a * b).trace(), Rational(6, 5))
        self.assertTrue(_positive_form([a, b]))
        self.assertEqual(_denominator_bound([a, b]), 0)
        self.assertIs(finite_action([a, b]), False)

    def test_mixed_conjugated_finite_group(self):
        # A sign change and a 4-cycle, conjugated by the same rational map.
        p = Matrix([[2, 1, 0, 0], [0, 3, 1, 0], [0, 0, 4, 1], [0, 0, 0, 5]])
        a = p * diag(-1, 1, 1, 1) * p.inv()
        b = p * eye(4).permute_rows([1, 2, 3, 0]) * p.inv()
        self.assertEqual(len(_word_basis([a, b])), 16)
        scale = _denominator_bound([a, b])
        self.assertGreater(scale, 1)
        self.assertFalse(_stable_lattice([a, b], 1))
        self.assertTrue(_stable_lattice([a, b], scale))
        self.assertIs(finite_action(iter([a, b, eye(4), a])), True)

    def test_reducible_rational_representation(self):
        a = Matrix([[0, -Rational(2, 3)], [Rational(3, 2), 0]])
        g = diag(a, a, eye(2))
        self.assertEqual(g**4, eye(6))
        self.assertEqual(len(_word_basis([g])), 3)
        self.assertIs(finite_action([g]), True)

    def test_large_denominator_conjugation(self):
        q = 2**137 + 1
        a = Matrix([[0, -Rational(1, q)], [q, 0]])
        self.assertIs(finite_action([a]), True)


if __name__ == "__main__":
    unittest.main()

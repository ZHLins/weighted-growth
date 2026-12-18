"""Exact tests of the conjugation criterion and its module construction."""

from fractions import Fraction
import unittest

from sympy import Matrix, diag, eye, zeros

if __package__:
    from .adjoint import _virtual_unipotent, virtually_nilpotent
else:
    from adjoint import _virtual_unipotent, virtually_nilpotent


def _shear(n, row, col):
    x = eye(n)
    x[row, col] = 1
    return x


class AdjointTests(unittest.TestCase):
    def test_input(self):
        self.assertTrue(virtually_nilpotent([]))
        self.assertTrue(virtually_nilpotent([zeros(0)]))
        self.assertTrue(virtually_nilpotent([((Fraction(2, 3),),), ((-2,),)]))
        for bad in ([diag(1, 0)], [eye(2), eye(3)], [zeros(1, 2)], [[[1.0]]]):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    virtually_nilpotent(bad)

    def test_commuting(self):
        a = Matrix([[2, 3], [5, 7]])
        self.assertTrue(virtually_nilpotent([a, a.inv(), a ** 5]))

    def test_finite_group(self):
        a = Matrix([[0, -1], [1, -1]])
        b = Matrix([[0, 1], [1, 0]])
        self.assertTrue(virtually_nilpotent([a, b]))

    def test_infinite_dihedral_group(self):
        # The complex eigenvalues have modulus one but nonintegral trace.
        a = Matrix([[3, -4], [4, 3]]) / 5
        b = diag(1, -1)
        self.assertEqual(b * a * b, a.inv())
        self.assertTrue(virtually_nilpotent([a, b]))
        self.assertFalse(virtually_nilpotent([a, diag(2, 1)]))

    def test_infinite_monomial_group(self):
        a = diag(2, 3, 5)
        b = Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
        self.assertTrue(virtually_nilpotent([a, b]))

    def test_unipotent_group_after_basis_change(self):
        a = _shear(3, 0, 1)
        b = _shear(3, 1, 2)
        self.assertNotEqual(a * b, b * a)
        self.assertTrue(virtually_nilpotent([a, b]))
        p = Matrix([[1, 2, 3], [4, 1, 1], [1, 3, 2]])
        self.assertTrue(virtually_nilpotent([p * g * p.inv() for g in [2*a, -3*b]]))

    def test_unipotent_extension_with_separate_character(self):
        a = diag(_shear(2, 0, 1), 2)
        b = diag(1, -1, 3)
        self.assertTrue(virtually_nilpotent([a, b]))
        self.assertFalse(virtually_nilpotent([a, b, _shear(3, 1, 2)]))

    def test_affine_semidirect_product(self):
        x = _shear(2, 0, 1)
        self.assertTrue(virtually_nilpotent([x, diag(1, -1)]))
        self.assertFalse(virtually_nilpotent([x, diag(1, 2)]))

    def test_opposite_shears(self):
        # W consists only of scalars here. The double commutant condition
        # holds, so the final finiteness test on W' is essential.
        x = _shear(2, 0, 1)
        self.assertFalse(virtually_nilpotent([x, x.T]))

    def test_nonsplit_extensions(self):
        # Same composition factors in opposite orders. The first module
        # retains two good layers and the dual retains neither of them.
        a = diag(1, 1, 2)
        b = Matrix([[1, 1, 0], [0, 1, 1], [0, 0, 1]])
        self.assertEqual(_virtual_unipotent([a, b]), eye(3)[:, :2])
        self.assertEqual(_virtual_unipotent([a, b.T]), zeros(3, 0))

    def test_irreducible_rational_factors(self):
        a = Matrix([[0, -1], [1, -1]])
        b = Matrix([[3, -4], [4, 3]]) / 5
        self.assertEqual(_virtual_unipotent([diag(a, b)]), eye(4)[:, :2])


if __name__ == "__main__":
    unittest.main()

"""Exact examples for commuting summands and central ideals."""

import unittest
from fractions import Fraction
from itertools import permutations, product

from sympy import Matrix, diag, eye, ones, zeros

if __package__:
    from .algebra_split import central_projection, central_split
else:
    from algebra_split import central_projection, central_split


def _unit(n, i, j):
    x = zeros(n)
    x[i, j] = 1
    return x


def _flat(x):
    return x.reshape(x.rows ** 2, 1)


def _perms(n):
    return [eye(n).extract(range(n), p) for p in permutations(range(n))]


class AlgebraTests(unittest.TestCase):
    def check(self, slices):
        split = central_split(iter(slices))
        basis, h = split.algebra, split.projection
        self.assertEqual(central_projection(slices), h)
        self.assertTrue(all(x.is_Integer for x in h))
        r = basis[0].rows
        cols = Matrix.hstack(*map(_flat, basis))
        self.assertEqual(cols.rank(), len(basis))
        self.assertEqual(h.rows, len(basis) - len(split.ideal))
        self.assertEqual((h * cols).rank(), h.rows)

        # Independent, direct equations for [x a,b] on each basis pair.
        equations = []
        for a, b in product(basis, repeat=2):
            equations.append(Matrix.hstack(*(_flat(x*a*b - b*x*a) for x in basis)))
        direct = Matrix.vstack(*equations)
        self.assertEqual(direct.rank(), h.rows)
        for v in direct.nullspace():
            self.assertTrue((h * cols * v).is_zero_matrix)
        e, f = split.idempotent, split.residual
        self.assertEqual(e + f, eye(r))
        self.assertEqual(e * e, e)
        self.assertTrue((h * _flat(e)).is_zero_matrix)
        self.assertEqual(cols.row_join(_flat(e)).rank(), len(basis))
        for a in basis:
            self.assertEqual(e * a, a * e)
            for z in split.ideal:
                self.assertTrue((h * _flat(a * z)).is_zero_matrix)
                self.assertEqual(a * z, z * a)
        self.assertEqual(len(split.ideal), len(split.remainder) +
                         Matrix.hstack(*(_flat(e*x) for x in basis)).rank())
        return split

    def test_input(self):
        self.assertEqual(central_projection([], dim=2), zeros(0, 4))
        self.assertEqual(central_split([], dim=0).idempotent, zeros(0))
        self.assertEqual(central_projection([[[Fraction(1, 7)]]]), zeros(0, 1))
        for bad in ([], [eye(2), eye(3)], [eye(2), [[1, 2]]], [[[0.1]]]):
            with self.assertRaises(ValueError):
                central_projection(bad)

    def test_commuting_nondiagonalizable(self):
        a = _unit(2, 0, 1)
        z = self.check([a, eye(2), 2*a, zeros(2)])
        self.assertEqual(z.idempotent, eye(2))
        self.assertEqual(z.remainder, ())
        self.assertEqual(z.projection.shape, (0, 4))

    def test_full_matrix_algebra(self):
        basis = [_unit(2, i, j) for i, j in product(range(2), repeat=2)]
        z = self.check(basis)
        self.assertEqual(z.projection, eye(4))
        self.assertEqual(z.ideal, ())

    def test_unsplit_affine_extension(self):
        # Upper triangular matrices have a commutative diagonal quotient,
        # yet these two affine generators already encode binary strings.
        x, y = diag(2, 1), Matrix([[2, 1], [0, 1]])
        z = self.check([x, y])
        self.assertEqual(z.idempotent, zeros(2))
        self.assertEqual(z.projection.rows, 3)
        self.assertFalse((z.projection * _flat(eye(2))).is_zero_matrix)
        self.assertFalse((z.projection * _flat(x - y)).is_zero_matrix)

    def test_positive_affine_extension(self):
        p = Matrix([[0, 1], [1, 1]])
        generators = [Matrix([[4, 1+2*b], [0, 8]]) for b in (0, 1)]
        positive = [p.inv() * x * p for x in generators]
        self.assertTrue(all(t > 0 for x in positive for t in x))
        self.assertEqual(self.check(positive).ideal, ())
        for n in range(1, 5):
            seen = set()
            for word in product((0, 1), repeat=n):
                x = eye(2)
                for b in word:
                    x *= generators[b]
                formula = sum(4**j * (1+2*b) * 8**(n-1-j)
                              for j, b in enumerate(word))
                self.assertEqual(x[0, 1], formula)
                seen.add(x[0, 1])
            self.assertEqual(len(seen), 2**n)

    def test_nonsplit_nilpotent_ideal(self):
        a, b = _unit(3, 0, 1), _unit(3, 1, 2)
        z = self.check([a, b, a*b])
        self.assertEqual(z.idempotent, zeros(3))
        self.assertEqual(len(z.remainder), 1)
        self.assertEqual(z.remainder[0] ** 2, zeros(3))
        self.assertTrue((z.projection * _flat(a*b)).is_zero_matrix)

    def test_mixed_central_ideal(self):
        a, b = _unit(4, 1, 2), _unit(4, 2, 3)
        e = diag(1, 0, 0, 0)
        z = self.check([e, a, b, a*b])
        self.assertEqual(z.idempotent, e)
        self.assertEqual(len(z.ideal), 2)
        self.assertEqual(len(z.remainder), 1)
        self.assertEqual(e * z.remainder[0], zeros(4))

    def test_conjugated_blocks(self):
        p = Matrix([[1, 1, 1], [1, 2, 1], [1, 1, 3]])
        q = p.inv()
        e = p * diag(1, 0, 0) * q
        data = [p * _unit(3, i, j) * q for i, j in product([1, 2], repeat=2)]
        z = self.check(data)
        self.assertEqual(z.idempotent, e)
        self.assertEqual(z.projection.rows, 4)
        self.assertTrue((z.projection * _flat(7*e)).is_zero_matrix)
        self.assertFalse((z.projection * _flat(data[1])).is_zero_matrix)

    def test_finite_sign_family(self):
        # R D C is a permutation matrix. The invariant scalar line splits.
        z = self.check(_perms(3))
        self.assertEqual(z.idempotent, ones(3)/3)
        self.assertEqual(z.projection.rows, 4)

    def test_observable_sign_family(self):
        # R D C is diag(1+sum(signs), P). Both the varying scalar and the
        # invariant line in the permutation representation must disappear.
        data = [diag(1+s, p) for s in (-2, 0, 2) for p in _perms(3)]
        z = self.check(data)
        self.assertEqual(z.idempotent, diag(1, ones(3)/3))
        self.assertEqual(z.projection.rows, 4)
        for p in _perms(3):
            self.assertEqual(z.projection * _flat(diag(0, p)),
                             z.projection * _flat(diag(1337, p)))


if __name__ == "__main__":
    unittest.main()

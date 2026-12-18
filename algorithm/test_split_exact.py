"""Tests for deterministic rational splitting and the modular lattice."""

from itertools import islice
import unittest

from sympy import Poly, QQ, Symbol, ZZ

if __package__:
    from .split_exact import (_good_reduction, _lifts, _one_factor,
                              _short_vector, split_squarefree)
else:
    from split_exact import (_good_reduction, _lifts, _one_factor,
                             _short_vector, split_squarefree)


x = Symbol("x")


class SplitTests(unittest.TestCase):
    def check_factors(self, *irreducibles):
        expected = [Poly(f, x, domain=QQ).monic() for f in irreducibles]
        f = Poly(-11, x, domain=QQ)
        for factor in expected:
            f *= factor
        self.assertCountEqual(split_squarefree(f), expected)

    def test_constant_linear_and_zero_root(self):
        self.check_factors()
        self.check_factors(5*x - 3)
        self.check_factors(x, x + 2, 2*x - 3)
        for bad in (0, (x+1)**2):
            with self.assertRaises(ValueError):
                split_squarefree(Poly(bad, x))

    def test_reducible_at_every_good_prime(self):
        # Eighth and sixteenth cyclotomic polynomials. A test that searches
        # only for irreducible reductions cannot certify either one.
        self.check_factors(x**4 + 1)
        self.check_factors(x**8 + 1)

    def test_nonlinear_rational_factors(self):
        self.check_factors(3*x**3 - 2, 2*x**2 - 3, 11*x + 5, x**4 + 1)

    def test_large_coefficients(self):
        b = 2**350 + 13
        self.check_factors(x - b, x + b + 2, x**2 + 1)

    def test_skip_bad_primes(self):
        b = 2 * 3 * 5 * 7 * 11 * 13
        f = Poly((x-1)*(x-1-b), x, domain=ZZ)
        self.assertEqual(_good_reduction(f)[1], 17)
        self.check_factors(x-1, x-1-b)

    def test_modular_lattice(self):
        f = Poly((x**2 + 1)*(x**3 + 2), x, domain=ZZ)
        reduction, p = _good_reduction(f)
        part = _one_factor(reduction, p)
        self.assertLess(part.degree(), f.degree())
        lifts = _lifts(f, part, reduction.exquo(part), p)
        for g, m in islice(lifts, 7):
            self.assertTrue(f.rem(g, auto=False).trunc(m).is_zero)
            v = _short_vector(f.degree(), g, m)
            self.assertFalse(v.is_zero)
            self.assertLess(v.degree(), f.degree())
            self.assertTrue(v.rem(g, auto=False).trunc(m).is_zero)
        self.assertGreater(f.gcd(v).degree(), 0)


if __name__ == "__main__":
    unittest.main()

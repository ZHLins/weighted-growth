"""Exact checks for projective local certificates and observed obstructions."""

from fractions import Fraction
from unittest import TestCase

from sympy import Matrix, diag, eye, kronecker_product as kron, ones, zeros

if __package__:
    from .adjoint import virtually_nilpotent
    from .projective import projective_test, verify_projective
else:
    from adjoint import virtually_nilpotent
    from projective import projective_test, verify_projective


def output(gens, c, r, w):
    x = r
    for j in w:
        x = x*gens[j]
    return x*c


class ProjectiveTests(TestCase):
    def check_model(self, gens, c, r):
        result = projective_test(gens, c, r)
        self.assertIs(result.slow, True)
        check = verify_projective(gens, c, r, result.h, result.b)
        self.assertTrue(check)
        self.assertEqual(result.states, check.states)
        d, k = c.shape
        self.assertLessEqual(result.states, d*k**3)
        self.assertLessEqual(result.search_states, d*k*(d*k+1))
        for w in result.witnesses:
            self.assertNotEqual(output(gens, c, r, w).det(), 0)
        return result

    def test_reject_bad_inputs(self):
        for bad in ([[0.25]], [["1+2"]], [[False]], [[1, 1]]):
            with self.assertRaises(ValueError):
                projective_test([bad], [[1]], [[1]])
        with self.assertRaises(ValueError):
            projective_test([], eye(2), eye(3))
        for h, b in ((eye(2), []), (zeros(2), [eye(2)]),
                     (eye(2), [diag(1, 0)]), (eye(2), [eye(1)])):
            with self.assertRaises(ValueError):
                verify_projective([eye(2)], eye(2), eye(2), h, b)
        self.assertTrue(projective_test([[[Fraction(3, 2)]]], [["1/3"]], [[2]]).slow)

    def test_empty_and_zero(self):
        self.check_model([], zeros(2, 0), zeros(0, 2))
        self.check_model([], eye(2), eye(2))
        c = eye(2).col_join(zeros(2))
        r = zeros(2).row_join(eye(2))
        a = self.check_model([diag(1, 2, 3, 4), c*r], c, r)
        self.assertEqual((a.method, a.witnesses), ("zero output", ()))
        # The independent verifier tests the proposed identity. Unobserved
        # guesses cannot yield a negative growth decision.
        u, v = Matrix([[1, 2], [0, 1]]), Matrix([[1, 0], [2, 1]])
        self.assertTrue(verify_projective([eye(4), c*r], c, r, u, [u, v]))
        self.assertFalse(verify_projective([], eye(2), eye(2), u, []))

    def test_hidden_noncommuting_finite_action(self):
        # A scalar channel and a nonabelian finite action use the same
        # letters. Independent rational basis changes hide both factors.
        p = Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
        q = Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
        local = ones(3) + diag(1, 2, 3)
        ambient = ones(6) + eye(6)
        c = ambient.inv()*kron(Matrix([1, 1]), eye(3))*local
        r = local.inv()*kron(Matrix([[1, 1]]), eye(3))*ambient
        gens = [ambient.inv()*kron(diag(1, -1), p)*ambient,
                ambient.inv()*kron(diag(1, 2), q)*ambient, c*r]
        self.assertEqual(r*gens[0]*c, zeros(3))
        a = self.check_model(gens, c, r)
        self.assertIn((1, 0), a.witnesses)
        self.assertEqual(a.b[0], -local.inv()*p*local/3)
        self.assertNotEqual(a.b[0]*a.b[1], a.b[1]*a.b[0])

    def test_longer_right_overlap(self):
        p = Matrix([[0, 1], [1, 0]])
        c = eye(2).col_join(zeros(4, 2))
        t = Matrix([[1, 1, 0], [0, 0, 1], [0, 0, 0]])
        g = Matrix([[0, 0, 0], [0, 0, 0], [1, 0, 0]])
        gens = [kron(g, p), kron(t, eye(2)), c*c.T]
        a = self.check_model(gens, c, c.T)
        self.assertIn((1, 1, 0), a.witnesses)
        self.assertEqual(a.b[0], p)

    def test_left_only_overlap_with_noncentral_anchor(self):
        # A_0 C = 0. Only a left ratio can determine B_0.
        p, h = Matrix([[0, 1], [1, 0]]), diag(2, 1)
        c = eye(2).col_join(zeros(2))
        r = h*c.T
        gens = [kron(Matrix([[0, 1], [0, 0]]), p),
                kron(Matrix([[1, 0], [1, 1]]), eye(2)), c*r]
        self.assertEqual(gens[0]*c, zeros(4, 2))
        a = self.check_model(gens, c, r)
        self.assertEqual(a.b[0], p)
        self.assertIn((0, 1), a.witnesses)

    def test_nonempty_anchor_and_cut_letter(self):
        h = diag(3, 1)
        p = Matrix([[0, 1], [1, 0]])
        c = eye(2).col_join(zeros(2))
        r = zeros(2).row_join(h)
        gens = [kron(Matrix([[0, 0], [1, 0]]), eye(2)),
                kron(eye(2), p), c*r]
        a = self.check_model(gens, c, r)
        self.assertNotIn((), a.witnesses)
        self.assertEqual(a.h, h)
        self.assertEqual(a.b, (eye(2), p, h))

    def test_singular_output_and_wrong_guess_are_inconclusive(self):
        a = projective_test([diag(0, 1)], eye(2), eye(2))
        self.assertIsNone(a.slow)
        self.assertEqual(a.failure, (0,))
        c = eye(2).col_join(zeros(2))
        j = Matrix([[1, 1], [0, 1]])
        g = Matrix.vstack(zeros(2).row_join(eye(2)), j.row_join(zeros(2)))
        check = verify_projective([g], c, c.T, eye(2), [eye(2)])
        self.assertFalse(check)
        self.assertEqual(check.failure, (0, 0))
        a = projective_test([g], c, c.T)
        self.assertIsNone(a.slow)
        self.assertEqual(a.failure, (0, 0))
        # A valid model exists despite the absence of one-letter overlaps.
        self.assertTrue(verify_projective([g], c, c.T, eye(2), [(j + eye(2))/2]))

    def test_negative_requires_actual_long_outputs(self):
        c = eye(2).col_join(zeros(2))
        u = Matrix([[1, 2], [0, 1]])
        gens = [Matrix.vstack(zeros(2).row_join(eye(2)),
                              x.row_join(zeros(2))) for x in (u, u.T)] + [c*c.T]
        a = projective_test(gens, c, c.T)
        self.assertIs(a.slow, False)
        self.assertTrue(any(len(w) >= 2 for w in a.witnesses))
        values = [output(gens, c, c.T, w) for w in a.witnesses]
        self.assertTrue(all(x.det() for x in values))
        self.assertFalse(virtually_nilpotent(values))

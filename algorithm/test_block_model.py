"""Tests of the compressed common factor and independent row support checks."""

from unittest import TestCase

from sympy import Matrix, diag, eye, kronecker_product as kron, zeros

if __package__:
    from .block_model import block_test, compressed_verify
    from .check_structural import coupled
    from .projective import verify_projective
else:
    from block_model import block_test, compressed_verify
    from check_structural import coupled
    from projective import verify_projective


class BlockTests(TestCase):
    def test_coupled_standard_actions(self):
        for n in (0, 2):
            gens, c, r = coupled(4, n, 2)
            result = block_test(gens, c, r)
            self.assertIs(result.slow, True)
            self.assertEqual(result.width, 4)
            self.assertLessEqual(result.states, 4*c.rows)
            self.assertLessEqual(result.forms, c.rows*(c.rows+1)//2)
            self.assertGreater(result.forms, 0)

    def test_one_block_matches_direct_tensor_check(self):
        h = diag(3, 2)
        p = Matrix([[0, 1], [1, 0]])
        q = Matrix([[1, 2], [0, 1]])
        gens = [2*p, -3*q]
        for b, ok in (([p, q], True), ([p, p], False)):
            direct = verify_projective(gens, eye(2), h, h, b)
            small = compressed_verify(gens, eye(2), h, h, b)
            self.assertEqual(direct.valid, ok)
            self.assertEqual(small.valid, ok)
            self.assertEqual(small.failure, direct.failure)
            self.assertLessEqual(small.states, 4)
            self.assertEqual(small.forms, 0)

    def test_noncentral_anchor_and_row_collapse(self):
        p = Matrix([[0, 1], [1, 0]])
        h = diag(2, 1)
        c, r = eye(4), kron(eye(2), h)
        gens = [kron(Matrix([[0, 2], [0, -3]]), p), c*r, zeros(4)]
        result = compressed_verify(gens, c, r, h, [p, h, eye(2)])
        self.assertTrue(result)
        self.assertIs(block_test(gens, c, r).slow, True)

    def test_hidden_cross_block_violation(self):
        # The first compression is row sparse, the second is not.
        t = Matrix([[1, 0, 1], [0, 1, 0], [0, 1, 0]])
        p = Matrix([[0, 1], [1, 0]])
        gens = [kron(t, p)]
        c = eye(6)[:, :4]
        result = compressed_verify(gens, c, c.T, eye(2), [p])
        self.assertFalse(result)
        self.assertEqual((result.stage, result.failure), ("block row", (0, 0)))
        self.assertIsNone(block_test(gens, c, c.T).slow)

    def test_unseen_letter_requires_full_verification(self):
        # F(a) vanishes. At aa the two blocks cease to be proportional.
        y = diag(1, 1, 1, 2)
        g = Matrix.vstack(zeros(4).row_join(eye(4)), y.row_join(zeros(4)))
        c = eye(8)[:, :4]
        result = compressed_verify([g], c, c.T, eye(2), [eye(2)])
        self.assertFalse(result)
        self.assertEqual((result.stage, result.failure), ("proportionality", (0, 0)))
        self.assertIsNone(block_test([g], c, c.T).slow)

    def test_nonnilpotent_guesses_give_no_negative_decision(self):
        u = Matrix([[1, 2], [0, 1]])
        gens = [kron(eye(2), x) for x in (u, u.T)]
        self.assertTrue(compressed_verify(gens, eye(4), eye(4), eye(2), [u, u.T]))
        self.assertIsNone(block_test(gens, eye(4), eye(4)).slow)

    def test_zero_and_missing_width(self):
        c = eye(8)[:, :4]
        r = eye(8)[4:, :]
        self.assertIs(block_test([c*r], c, r).slow, True)
        self.assertEqual(block_test([], eye(5), eye(5)).width, 0)
        self.assertIsNone(block_test([], eye(5), eye(5)).slow)

    def test_invalid_model(self):
        for h, b in ((eye(3), [eye(3)]), (eye(2), []),
                     (eye(2), [zeros(2)]), (zeros(2), [eye(2)])):
            with self.assertRaises(ValueError):
                compressed_verify([eye(4)], eye(4), eye(4), h, b)
        with self.assertRaises(ValueError):
            block_test([[[0.1]]], eye(1), eye(1))

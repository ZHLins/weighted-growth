"""Tests for a prescribed block representation in unknown coordinates."""

from unittest import TestCase
from unittest.mock import patch

from sympy import Matrix, diag, eye, kronecker_product as kron, zeros

if __package__:
    from . import hidden_block as hb
else:
    import hidden_block as hb


class HiddenBlockTests(TestCase):
    def test_forced_antidiagonal_change(self):
        # Matching traces forces scalar 1. The two eigenspaces must
        # exchange places, so imposing P_ii = 1 would lose all solutions.
        a = diag(2, 3)
        b = diag(3, 2)
        self.assertFalse(hb.compressed_verify([a], eye(2), eye(2), eye(2), [b]))
        self.assertTrue(hb.hidden_block([a], eye(2), eye(2), eye(2), [b]))
        self.assertFalse(hb.hidden_block([a], eye(2), eye(2), eye(2), [diag(3, 4)]))

    def test_one_common_basis(self):
        # Each requested similarity is possible on its own. They
        # cannot hold simultaneously for the same repeated input.
        a = diag(2, 3)
        self.assertFalse(hb.hidden_block([a, a], eye(2), eye(2), eye(2),
                                         [a, diag(3, 2)]))

    def test_initial_and_delayed_outputs(self):
        self.assertTrue(hb.hidden_block([], eye(2), diag(2, 3), diag(3, 2), []))
        self.assertFalse(hb.hidden_block([], eye(2), diag(1, 0), eye(2), []))
        # The empty and one-letter outputs are I and 0, but the square
        # gives a nonscalar. The zero output cannot prune its prefix.
        g = Matrix.vstack(zeros(2).row_join(eye(2)), diag(2, 3).row_join(zeros(2)))
        c = eye(4)[:, :2]
        self.assertFalse(hb.hidden_block([g], c, c.T, eye(2), [eye(2)]))

    def test_direct_two_blocks_does_not_require_group_growth(self):
        u = Matrix([[1, 2], [0, 1]])
        reset = Matrix([[1, 0], [-3, 0]])
        gens = [kron(eye(2), u), kron(eye(2), u.T), kron(reset, eye(2)), zeros(4)]
        with patch.object(hb, "groebner", side_effect=AssertionError):
            self.assertTrue(hb.hidden_block(gens, eye(4), eye(4), eye(2),
                                            [u, u.T, eye(2), eye(2)]))

    def test_cross_constraints_use_every_column_of_first_row(self):
        y = Matrix([[0, 2], [3, 0]])
        for m, multiple in ((Matrix([[1, 0], [2, 0]]), True),
                            (Matrix([[1, 2], [0, 0]]), False)):
            z = kron(m, y)
            self.assertFalse(any(hb._minors(z, y)))
            self.assertEqual(not any(hb._cross(z, 2)), multiple)

    def test_scalar_delegation_and_invalid_models(self):
        j = Matrix([[1, 1], [0, 1]])
        self.assertFalse(hb.hidden_block([j], eye(2), eye(2), [[2]], [[[-3]]]))
        for h, b in ((eye(3), [eye(3)]), (eye(2), []),
                     (eye(2), [zeros(2)]), (zeros(1), [eye(1)])):
            with self.assertRaises(ValueError):
                hb.hidden_block([eye(4)], eye(4), eye(4), h, b)

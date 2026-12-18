"""Exact checks of the local simultaneous row-sparsity decision."""

from fractions import Fraction
from unittest import TestCase

from sympy import Matrix, diag, eye, zeros

if __package__:
    from .hidden_basis import hidden_basis
else:
    from hidden_basis import hidden_basis


class HiddenBasisTests(TestCase):
    def test_input_and_zero(self):
        for a in ([[0.5]], [["2+2"]], [[True]], [[1, 1]]):
            with self.assertRaises(ValueError):
                hidden_basis([a], [[1]], [[1]])
        with self.assertRaises(ValueError):
            hidden_basis([], eye(2), eye(2), max_symbolic_rank=-1)
        self.assertTrue(hidden_basis([[[Fraction(1, 3)]]], [["2/3"]], [[1]]).sparse)
        self.assertTrue(hidden_basis([], zeros(3, 0), zeros(0, 3)).sparse)
        a = hidden_basis([], zeros(3, 2), zeros(2, 3))
        self.assertEqual((a.sparse, a.states, a.outputs), (True, 0, 0))

    def test_empty_word(self):
        j = Matrix([[1, 1], [0, 1]])
        a = hidden_basis([zeros(2)], eye(2), j)
        self.assertEqual((a.sparse, a.states, a.outputs), (False, 1, 1))
        self.assertFalse(hidden_basis([], eye(2), j, shortcuts=False).sparse)

    def test_obstruction_appears_after_two_steps(self):
        # The compressed generator vanishes but its square compresses to J.
        j = Matrix([[1, 1], [0, 1]])
        g = Matrix.vstack(zeros(2).row_join(eye(2)), j.row_join(zeros(2)))
        r = eye(2).row_join(zeros(2))
        a = hidden_basis([g], r.T, r)
        self.assertFalse(a.sparse)
        self.assertEqual((a.states, a.outputs), (6, 3))
        self.assertFalse(hidden_basis([g], r.T, r, shortcuts=False).sparse)

    def test_complex_lines_required(self):
        # Every sparse basis must diagonalize y. Its eigenvalues 1 +/- i
        # are nonreal, and the second generator exchanges its eigenlines.
        y = Matrix([[1, -1], [1, 1]])
        gens = [y, diag(1, -1)]
        a = hidden_basis(gens, eye(2), eye(2), max_symbolic_rank=0)
        self.assertEqual((a.sparse, a.method), (True, "separating spectrum"))
        self.assertTrue(hidden_basis(gens, eye(2), eye(2), shortcuts=False).sparse)

    def test_anchor_order_and_rectangular_factor(self):
        # F(empty) = y, F(a) = 0, F(aa) = z*y. A one-step test would
        # miss the obstruction. The rational form closure must find it.
        p = Matrix([[1, 1], [1, 2]])
        y = p.inv()*diag(2, 3)*p
        r = eye(2).row_join(zeros(2))
        for z, ok in ((Matrix([[1, 0], [1, 0]]), True),
                      (Matrix([[1, 1], [0, 0]]), False)):
            g = Matrix.vstack(zeros(2).row_join(eye(2)),
                              (p.inv()*z*p).row_join(zeros(2)))
            c = y.col_join(zeros(2))
            a = hidden_basis([g], c, r, max_symbolic_rank=0)
            self.assertEqual((a.sparse, a.method), (ok, "separating spectrum"))
            self.assertLessEqual(a.states, 10)
            self.assertIs(hidden_basis([g], c, r, shortcuts=False).sparse, ok)
        # With identity compression a separating output can first occur
        # at the square. The lifted route tests this case.
        g = Matrix.vstack(zeros(2).row_join(eye(2)), y.row_join(zeros(2)))
        a = hidden_basis([g], r.T, r, max_symbolic_rank=0)
        self.assertEqual((a.sparse, a.method), (True, "separating spectrum (lifted)"))

    def test_conjugated_singular_in_rank_three(self):
        p = Matrix([[1, 1, 2], [1, 2, 3], [0, 1, 2]])
        reset = Matrix([[1, 0, 0], [1, 0, 0], [0, 0, 0]])
        for b, expected in ((reset, True), (reset.T, False)):
            gens = [p.inv()*z*p for z in (diag(2, 3, 5), b)]
            a = hidden_basis(gens, eye(3), eye(3), max_symbolic_rank=0)
            self.assertIs(a.sparse, expected)
            self.assertEqual(a.method, "separating spectrum")
            self.assertLessEqual(a.states, 45)

    def test_forced_lines(self):
        p = Matrix([[1, 1, 0], [1, 0, 1], [0, 1, 1]])
        gens = [eye(3)[:, 0]*p[j, :] for j in range(3)]
        a = hidden_basis(gens, eye(3), eye(3), max_symbolic_rank=0)
        self.assertEqual((a.sparse, a.method), (True, "forced row lines"))
        b = eye(3)[:, 0]*(p[0, :] + p[1, :])
        for data in (gens+[b], gens[:2]+[b]):
            self.assertFalse(hidden_basis(data, eye(3), eye(3), max_symbolic_rank=0).sparse)

    def test_symbolic_cap_and_resonance(self):
        # An involution cannot be treated as a separating operator.
        p = Matrix([[1, 2], [3, 5]])
        gens = [p.inv()*diag(1, -1)*p]
        a = hidden_basis(gens, eye(2), eye(2), max_symbolic_rank=1)
        self.assertIsNone(a.sparse)
        b = hidden_basis(gens, eye(2), eye(2))
        self.assertEqual((b.sparse, b.method), (True, "Groebner"))

    def test_no_basis_with_semisimple_inputs(self):
        gens = [diag(2, 3), Matrix([[1, 1], [1, -1]])]
        for shortcuts in (True, False):
            a = hidden_basis(gens, eye(2), eye(2), shortcuts=shortcuts)
            self.assertIs(a.sparse, False)

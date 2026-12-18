"""Checks of the quotient realization against direct continuation outputs."""

import unittest
from itertools import product

from sympy import Matrix, diag, eye, ones, zeros

if __package__:
    from .action_split import quotient_action
    from .finite_action import _word_basis
else:
    from action_split import quotient_action
    from finite_action import _word_basis


def _row(x):
    return x.reshape(1, x.rows*x.cols)


def _flip(n, i):
    g = eye(n)
    g[i, i] = -1
    return g


def _swap(n, i, j):
    g = eye(n)
    g.row_swap(i, j)
    return g


class ActionTests(unittest.TestCase):
    def check(self, gens, c, r, words=None):
        obj = quotient_action(gens, c, r, words)
        h = obj.dimension
        projection = obj.split.projection
        self.assertEqual(obj.initial.shape, (1, h))
        self.assertEqual(obj.readout.shape, (h, projection.rows))
        self.assertEqual(len(obj.actions), len(gens))
        self.assertTrue(all(g.shape == (h, h) for g in obj.actions))
        self.assertEqual(_row(r)*obj.coordinates, obj.initial)
        basis = _word_basis(gens)

        # Evaluate all small continuations directly to check the dimension
        # of the reachable row space modulo all silent arrays.
        rows = []
        for w in basis:
            x = r * w
            z = _row(x) * obj.coordinates
            self.assertEqual(z * obj.readout, _row(x*c) * projection.T)
            for g, a in zip(gens, obj.actions):
                self.assertEqual(z * a, _row(x*g) * obj.coordinates)
            rows.append(Matrix.hstack(*(_row(x*u*c) * projection.T for u in basis)))
        self.assertEqual(Matrix.vstack(*rows).rank(), h)
        for word in product(range(len(gens)), repeat=2):
            s, w = obj.initial, eye(c.rows)
            for i in word:
                s = s * obj.actions[i]
                w = w * gens[i]
            self.assertEqual(s * obj.readout, _row(r*w*c) * projection.T)
        return obj

    def test_empty_and_commuting(self):
        self.assertEqual(quotient_action([], eye(2), eye(2)).dimension, 0)
        z = self.check([eye(3), diag(0, 1, 1)], eye(3), eye(3))
        self.assertEqual(z.dimension, 0)
        self.assertEqual(quotient_action([eye(2)], ((), ()), ()).dimension, 0)

    def test_invalid(self):
        for gs, c, r in (([eye(3)], eye(2), eye(2)),
                         ([eye(3)], eye(3), eye(2)),
                         ([Matrix([[0.1]])], eye(1), eye(1))):
            with self.assertRaises(ValueError):
                quotient_action(gs, c, r)
        with self.assertRaises(ValueError):
            quotient_action([eye(2)], eye(2), eye(2), words=[])

    def test_flag_recovers_all_signs(self):
        # With two coordinates in each sign array, the empty readout
        # forgets signs individually. The swap makes both observable.
        k, n = 2, 2
        d = k + 2*(n+1)
        c, r = zeros(d, k+1), zeros(k+1, d)
        c[:k, 1:] = eye(k)
        c[k, 0] = 1
        c[-n:, 1] = ones(n, 1)
        r[1:, :k] = eye(k)
        r[0, k:k+n+1] = ones(1, n+1)
        swap = eye(d)
        for i in range(n+1):
            swap.row_swap(k+i, k+n+1+i)
        gens = [c*r, _swap(d, 0, 1), swap]
        gens += [diag(eye(k), _flip(n+1, i), _flip(n+1, i)) for i in (1, 2)]
        z = self.check(gens, c, r)
        self.assertEqual(z.split.ideal, ())
        self.assertGreater(z.dimension, z.readout.rank())
        a, b = [z.initial * g for g in z.actions[-2:]]
        self.assertNotEqual(a, b)
        self.assertEqual(a*z.readout, b*z.readout)
        cont = z.actions[2]*z.actions[3]
        self.assertNotEqual(a*cont*z.readout, b*cont*z.readout)

    def test_observable_sign_family(self):
        # R D C = diag(1+sum signs, P). All sign flips become trivial.
        t = zeros(4, 2)
        t[0, :] = ones(1, 2)
        r = eye(4).row_join(t)
        c = r.T
        gens = [c*r, _swap(6, 1, 2), _swap(6, 2, 3), _flip(6, 4), _flip(6, 5)]
        z = self.check(gens, c, r)
        self.assertEqual(z.dimension, 4)
        for i in (0, 3, 4):
            self.assertEqual(z.actions[i], eye(4))
        self.assertNotEqual(z.actions[1]*z.actions[2], z.actions[2]*z.actions[1])

    def test_invisible_sign_family(self):
        # Here R D C is independent of signs before taking the central quotient.
        t = eye(3)[:, :1]
        r = Matrix.hstack(eye(3), t, zeros(3, 1))
        c = Matrix.vstack(eye(3), zeros(1, 3), t.T)
        gens = [c*r, _swap(5, 0, 1), _swap(5, 1, 2), _flip(5, 3), _flip(5, 4)]
        z = self.check(gens, c, r)
        self.assertEqual(z.dimension, 4)
        self.assertEqual(z.split.idempotent, ones(3)/3)
        for i in (0, 3, 4):
            self.assertEqual(z.actions[i], eye(4))

    def test_affine_flag(self):
        gens = [Matrix([[4, 1+2*b], [0, 8]]) for b in (0, 1)]
        z = self.check(gens, eye(2), eye(2))
        self.assertEqual(z.dimension, 3)
        self.assertNotEqual(z.initial*z.actions[0], z.initial*z.actions[1])

    def test_ordinary_and_padded_shears(self):
        a = Matrix([[1, 2], [0, 1]])
        gens = [a, a.T]
        z = self.check(gens, eye(2), eye(2))
        self.assertEqual(z.dimension, 4)
        c = eye(3)[:, :2]
        v = self.check([c*x*c.T for x in gens], c, c.T)
        self.assertEqual(v.dimension, 4)

    def test_nonsplit_silent_direction(self):
        a, b = eye(3), eye(3)
        a[0, 1] = b[1, 2] = 1
        words = _word_basis([a, b])
        words[0] += 2 * words[-1]
        z = self.check([a, b], eye(3), eye(3), list(reversed(words)))
        self.assertEqual(len(z.split.remainder), 1)
        self.assertEqual(z.dimension, 3)
        self.assertNotEqual(a * b, b * a)
        self.assertEqual(z.actions[0]*z.actions[1], z.actions[1]*z.actions[0])


if __name__ == "__main__":
    unittest.main()

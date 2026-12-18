"""Independent small examples for the modular failure checker."""
import unittest

if __package__:
    from .residue_witness import check
    from .exact_growth import _mul
else:
    from residue_witness import check
    from exact_growth import _mul


A = [[[1, 1], [0, 1]], [[1, 0], [1, 1]]]


def reference(x, y, q):
    # Expand the actual two words at dimension two, with no sharing.
    u, v = "x", "y"
    for _ in range(2):
        u, v = u+u+v+u, u+v+u+u
    u, v = u*12, v*12
    for _ in range(2):
        u, v = u+v, v+u

    def ev(w):
        z = ((1, 0), (0, 1))
        for c in w:
            z = _mul(z, x if c == "x" else y)
        return z

    a, b = ev(u), ev(v)
    for i in range(2):
        for j in range(2):
            l, r = a[i][j] % q, b[i][j] % q
            if l != r:
                return [i, j, l, r]
    return None


class WitnessTests(unittest.TestCase):
    def test_one_sided(self):
        self.assertIsNone(check(A, 2, [], [0, 1]))
        self.assertEqual(check(A, 11, [], [0, 1]), [0, 1, 3, 8])
        self.assertEqual(check(A, 22, [], [0, 1]), reference(*A, 22))

    def test_order_and_reuse(self):
        x, y = A
        xy = _mul(x, y)
        for q in (7, 11, 17, 121):
            self.assertEqual(check(A, q, [[0, 1], [2, 2]], [3, 0]),
                             reference(_mul(xy, xy), x, q))

    def test_denominators_and_singular(self):
        x = [["-1/2", "1/3"], [0, "2/5"]]
        for q in (10, 11, 22, 33):
            self.assertEqual(check([x, A[1]], q, [], [0, 1]),
                             reference([[-15, 10], [0, 12]], A[1], q))
        self.assertIsNone(check([[[1, 0], [0, 0]], A[1]], 11, [], [0, 1]))

    def test_large_formal_length(self):
        self.assertIsNone(check([[[1]]], 9, [[i, i] for i in range(256)], [256, 0]))

    def test_invalid(self):
        for args in (([], 2, [], [0, 0]), (A, 0, [], [0, 0]),
                     (A, 11, [[0, 2]], [0, 1]), (A, 11, [], [True, 1]),
                     (A, 11, [], [-1, 1]), ([[[0.3]]], 2, [], [0, 0])):
            with self.assertRaises(ValueError):
                check(*args)

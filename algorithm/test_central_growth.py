"""End-to-end separation tests, including two independent obstructions."""
from unittest import TestCase
from unittest.mock import patch
from sympy import Matrix, diag, eye, ones, zeros

if __package__:
    from . import central_growth as cg
    from .test_action_split import _swap, _flip
else:
    import central_growth as cg
    from test_action_split import _swap, _flip


def _encode(data):
    return [[[int(v) for v in row] for row in x.tolist()] for x in data]


def signs(n, visible=True):
    """The two rank-parameter obstructions from Proposition 6.26."""
    k = 4 if visible else 3
    t = zeros(k, n)
    t[0, :] = ones(1, n)
    if visible:
        r = eye(k).row_join(t)
        c = r.T
        d = k + n
    else:
        r = Matrix.hstack(eye(k), t, zeros(k, n))
        c = Matrix.vstack(eye(k), zeros(n, k), t.T)
        d = k + 2*n
    return _encode([c*r, _swap(d, k-3, k-2), _swap(d, k-2, k-1)] +
                   [_flip(d, j) for j in range(k, d)])


def reset(n):
    k = 2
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
    return _encode([c*r, _swap(d, 0, 1), swap] +
                   [diag(eye(k), _flip(n+1, i), _flip(n+1, i)) for i in range(1, n+1)])


class CentralGrowthTests(TestCase):
    def test_domain(self):
        for item in ([], [[]], [[[0.0]]], [[[0]], [[0,1]]]):
            with self.assertRaises(ValueError):
                cg.central_growth(item)

    def test_zero_rank_one(self):
        data = [[[0,0],[0,0]], [[0,1],[0,0]]]
        self.assertTrue(cg.central_growth(data).slow)

    def test_commuting_algebra(self):
        result = cg.central_growth(_encode([diag(1, 2, 0), diag(2, 5, 1)]))
        self.assertTrue(result.slow)
        self.assertEqual(result.records[0].action_dimension, 0)

    def test_signs(self):
        with patch.object(cg, "rank_growth", side_effect=AssertionError):
            for visible in (True, False):
                for n in (1, 3):
                    ans = cg.central_growth(signs(n, visible))
                    self.assertTrue(ans.slow)
                    self.assertEqual(ans.fallback_probes, 0)
                    x, = ans.records
                    self.assertEqual(x.action_dimension, 4)
                    self.assertEqual(x.split_rank, 1 + int(visible))
                    self.assertIn(x.method, ("finite quotient", "row-sparse quotient"))

    def test_reset(self):
        with patch.object(cg, "rank_growth", side_effect=AssertionError):
            ans = cg.central_growth(reset(2))
            self.assertTrue(ans.slow)
            x, = ans.records
            self.assertEqual(x.central_ideal, 0)
            self.assertEqual(x.method, "quadratic row test")
            self.assertGreater(x.quadratic_states, 0)

    def test_upper_extension(self):
        data = _encode([diag(Matrix([[4, 1+2*b],[0, 8]]), 0) for b in (0,1)])
        ans = cg.central_growth(data, analyze_only=True)
        self.assertFalse(ans.slow is None)
        self.assertFalse(ans.slow)
        self.assertEqual(ans.reason, "quotient group")
        self.assertEqual(ans.records[0].central_ideal, 0)

    def test_nonsplit(self):
        a, b = eye(3), eye(3)
        a[0, 1] = b[1, 2] = 1
        ans = cg.central_growth(_encode([diag(a,0), diag(b,0)]))
        self.assertTrue(ans.slow)
        self.assertEqual(len(ans.records), 2)
        for x in ans.records:
            self.assertEqual(x.split_rank, 0)
            self.assertEqual(x.silent_remainder, 1)
            self.assertEqual(x.method, "commuting quotient")

    def test_group_only(self):
        a = Matrix([[1,1],[0,1]])
        self.assertFalse(cg.central_growth(_encode([a, a.T])).slow)

    def test_partial_and_fallback(self):
        a = Matrix([[1,1,0],[0,1,0],[0,0,0]])
        b = Matrix([[1,0,1],[1,1,0],[2,1,1]])
        data = _encode([a, b])
        uncertain = cg.central_growth(data, analyze_only=True)
        self.assertIsNone(uncertain.slow)
        ans = cg.central_growth(data)
        self.assertFalse(ans.slow)
        self.assertEqual(ans.reason, "rank fallback")
        other = cg.central_growth(data, fallback="quotient")
        self.assertFalse(other.slow)
        self.assertEqual(other.reason, "quotient fallback")
        with self.assertRaises(ValueError):
            cg.central_growth(data, fallback="unknown")

"""Simultaneous block recognition for a specified invertible representation.

Inputs are exact rational matrices. The common change of coordinates may
have algebraic entries. No growth test is performed on the representation.
General symbolic elimination may be expensive even for small local ranks.
"""

from collections import deque

from sympy import Matrix, QQ, Rational, eye, groebner, symbols

if __package__:
    from .block_model import compressed_verify
    from .hidden_basis import _matrix, _new_vector, _outputs, hidden_basis
    from .projective import _inputs
else:
    from block_model import compressed_verify
    from hidden_basis import _matrix, _new_vector, _outputs, hidden_basis
    from projective import _inputs


def _tensor(x, y):
    return {(i, j): a*b for i, a in enumerate(x) if a
            for j, b in enumerate(y) if b}


def _pairs(gens, c, r, h, b):
    """Yield actual pairs spanning vec(F(w)) tensor vec(H B_w)."""
    # Right extension acts linearly on the prefix tensor. Projection
    # using C is also linear. The second reduction removes any dependence
    # of the final number of retained pairs on the ambient dimension.
    prefixes, images = {}, {}
    todo = deque([(r, h)])
    while todo:
        x, y = todo.popleft()
        if not _new_vector(_tensor(x, y), prefixes):
            continue
        f = x*c
        if _new_vector(_tensor(f, y), images):
            yield f, y
        if len(prefixes) == r.rows*r.cols*h.rows**2:
            break
        todo.extend((x*a, y*t) for a, t in zip(gens, b))


def _minors(z, y):
    # Each retained Y is invertible. Its nonzero pivot suffices for that
    # pair, implying all the minors. Every fixed minor is linear on the
    # output tensor, so they all vanish at every word.
    size = y.rows
    u, v = divmod(next(i for i, a in enumerate(y) if a), size)
    for i in range(0, z.rows, size):
        for j in range(0, z.cols, size):
            for s in range(size):
                for t in range(size):
                    if (s, t) != (u, v):
                        yield z[i+s, j+t]*y[u, v] - z[i+u, j+v]*y[s, t]


def _cross(z, size):
    # Once proportionality holds, a nonzero block has nonzero first
    # row. Two distinct occupied blocks would give a nonzero product.
    for i in range(0, z.rows, size):
        for j in range(z.cols):
            for t in range((j//size + 1)*size, z.cols):
                yield z[i, j]*z[i, t]


def hidden_block(gens, c, r, h, b):
    """Decide whether P F(w) P^-1 = M(w) tensor (H B_w) for all words.

    Here F(w) = R A_w C has order k. H and the B_j are specified units
    of a common positive width dividing k. Each M(w) may vary freely
    subject to at most one nonzero entry per row. The empty word is
    included. P must be the same invertible matrix for every word.

    The direct test uses rational linear algebra. In the general case
    the Gröbner calculation has 2 k^2 variables and degree at most four
    in its input equations. It is intentionally uncapped. A False answer
    excludes only this supplied model, even up to change of basis.
    """
    gens, c, r = _inputs(gens, c, r)
    h, b = _matrix(h), tuple(_matrix(t) for t in b)
    # The direct verifier also checks all width and invertibility conditions.
    direct = compressed_verify(gens, c, r, h, b)
    k, size = c.cols, h.rows
    if size == 1:
        return hidden_basis(gens, c, r).sparse
    if direct:
        return True

    # A general permutation or rescaling of the rows of P could change
    # the prescribed internal representation. Leave every entry free.
    ps, qs = symbols(f"p0:{k*k}"), symbols(f"q0:{k*k}")
    p, q = Matrix(k, k, ps), Matrix(k, k, qs)
    equations = list(p*q - eye(k))
    for f, y in _pairs(gens, c, r, h, b):
        equations.extend(_minors(p*f*q, y))
    if k > size:
        # Each cross product is linear on the symmetric square of vec(F).
        for f in _outputs(gens, c, r)[1]:
            equations.extend(_cross(p*f*q, size))
    basis = groebner(equations, *ps, *qs, domain=QQ, order="grevlex")
    # Weak Nullstellensatz over Q, allowing algebraic coordinates.
    return not basis.contains(Rational(1))

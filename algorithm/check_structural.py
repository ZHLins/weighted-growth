"""Reproducible examples for the two local criteria. No asymptotic inference."""
import json
from dataclasses import asdict

from sympy import Matrix, diag, eye, kronecker_product as kron, ones, zeros

if __package__:
    from .block_model import block_test, compressed_verify
    from .structural_growth import structural_growth
    from .projective import projective_test
    from .central_growth import sparse_certificate
    from .hidden_basis import hidden_basis
else:
    from block_model import block_test, compressed_verify
    from structural_growth import structural_growth
    from projective import projective_test
    from central_growth import sparse_certificate
    from hidden_basis import hidden_basis


def coupled(k, n, t=1):
    """Standard action on the sum-zero space, in e_i - e_last coordinates."""
    m = 1 if t == 1 else t+1
    c = kron(ones(n+1, 1), eye(m)[:, :t], eye(k))
    units = []
    for j in range(1, n+1):
        u = eye(n+1)
        u[j, j] = -1
        units.append(kron(u, eye(m*k)))
    for j in range(m-1):
        u = eye(m)
        u.row_swap(j, j+1)
        units.append(kron(eye(n+1), u, eye(k)))
    for j in range(k):
        u = eye(k).col_join(-ones(1, k))
        u.row_swap(j, j+1)
        units.append(kron(eye((n+1)*m), u[:k, :]))
    return units + [c*c.T], c, c.T


def hidden(k):
    p = eye(k)+ones(k)
    q = p.inv()
    s = eye(k)
    s.row_swap(0, 1)
    e = eye(k)
    e[-1, -1] = 0
    u = [diag(*range(1, k+1)), s, e]
    gens = [diag(p*y*q, 0) for y in u]
    c = gens[0][:, :k]
    return gens, c, eye(k+1)[:k, :]


def raw(gens):
    return [[[str(t) for t in row] for row in x.tolist()] for x in gens]


def check():
    data = {}
    for k in (2, 3, 5):
        gens, c, r = hidden(k)
        before, _ = sparse_certificate(gens, c, r)
        answer = hidden_basis(gens, c, r)
        assert not before and answer.sparse
        assert projective_test(gens, c, r).slow is None
        data[f"hidden-{k}"] = asdict(answer)
    for k, n, t in ((4, 2, 1), (4, 3, 1), (5, 2, 1), (4, 0, 2)):
        gens, c, r = coupled(k, n, t)
        answer = projective_test(gens, c, r)
        assert answer.slow is (True if t == 1 else None)
        data[f"coupled-{k}-{n}-{t}"] = dict(d=c.rows, rank=c.cols,
            method=answer.method, result=answer.slow, search=answer.search_states,
            tensors=answer.states, observations=len(answer.witnesses))
        if t == 1:
            compact = compressed_verify(gens, c, r, answer.h, answer.b)
            assert compact.valid and compact.states <= c.rows*k
            data[f"coupled-{k}-{n}-{t}"]["inverse"] = compact.states
    for n in (0, 2):
        gens, c, r = coupled(4, n, 2)
        block = block_test(gens, c, r)
        assert block.slow is True and block.width == 4
        data[f"block-4-{n}-2"] = asdict(block)
    data["decision"] = asdict(structural_growth(raw(coupled(4, 2)[0]), analyze_only=True))
    assert data["decision"]["slow"] is True
    return data


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))

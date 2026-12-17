"""Reproducible finite separation test for six pairs of integer matrices.

Usage: python -B law8.py
Set --table PATH to write every signature as a UTF-8 TSV.
No third-party modules or project files. All arithmetic uses Python integers.
"""

import argparse
from itertools import product
from pathlib import Path

I = (1, 0, 0, 1)
D = (2, 0, 0, 1)
R = (1, 1, 1, 1)
S = (0, 1, 1, 0)
T = (0, 1, 2, 0)
PAIRS = (
    ((2, 0, 0, 2), (3, 0, 0, 3)),
    (R, D), (D, R), (S, D), (D, S), (S, T)
)
NAMES = ("2I_3I", "R_D", "D_R", "S_D", "D_S", "S_T")
EXPECTED = {("xyxxyyyx", "xyyyxxyx"), ("yxxxyyxy", "yxyyxxxy")}


def multiply(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def word_value(word, pair):
    acc = I
    for letter in word:
        acc = multiply(acc, pair[0 if letter == "x" else 1])
    return acc


def entry_expansion(word, pair):
    # A separate implementation sums over all intermediate row/column indices.
    out = []
    for start, end in product(range(2), repeat=2):
        entry = 0
        for mids in product(range(2), repeat=len(word)-1):
            indices = (start,) + mids + (end,)
            term = 1
            for i, letter in enumerate(word):
                factor = pair["xy".index(letter)]
                term *= factor[2*indices[i] + indices[i+1]]
            entry += term
        out.append(entry)
    return tuple(out)


def check(table=None):
    buckets = {}
    rows = ["word\t" + "\t".join(name+"_"+ij for name in NAMES
                                 for ij in ("11", "12", "21", "22"))]
    for length in range(1, 9):
        for letters in product("xy", repeat=length):
            word = "".join(letters)
            signature = tuple(word_value(word, p) for p in PAIRS)
            if signature != tuple(entry_expansion(word, p) for p in PAIRS):
                raise RuntimeError("matrix evaluation mismatch for " + word)
            rows.append(word + "\t" + "\t".join(str(x) for a in signature for x in a))
            buckets.setdefault(signature, []).append(word)
        words = len(rows)-1
        if words != 2**(length+1)-2:
            raise RuntimeError("incomplete enumeration")
        if length < 8 and len(buckets) != words:
            raise RuntimeError("unexpected short collision")
        print(f"length<={length} words={words} signatures={len(buckets)}")
    collisions = {tuple(words) for words in buckets.values() if len(words)>1}
    if collisions != EXPECTED:
        raise RuntimeError(f"unexpected collision classes {collisions}")
    for u, v in sorted(collisions):
        print(f"{u} = {v}")
    if table is not None:
        table.write_bytes(("\n".join(rows) + "\n").encode("utf-8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path)
    check(parser.parse_args().table)

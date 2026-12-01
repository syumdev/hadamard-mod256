#!/usr/bin/env python3
"""Extract Goethals-Seidel words from verified matrices (for later Lean certificates).

For an order-n matrix H (n = 4m) whose top-left m x m block A is group-developed over
G = Z_a x Z_b (a*b = m; index i = i1*b + i2, a = 1 is the cyclic case), we look for words
a, b, c, d on G such that H is the Goethals-Seidel array (Sage layout)
    [[A, BR, CR, DR], [-BR, A, -D^T R, C^T R], [-CR, D^T R, A, -B^T R], [-DR, -C^T R, B^T R, A]]
with A..D developed over G and R the full back-diagonal (x -> -1 - x coordinatewise). The words are
accepted only if (1) H equals that array exactly, and (2) the sum of the four periodic
autocorrelations over G is 4m at 0 and 0 elsewhere (checked here with integer arithmetic).
Writes gs_words/<n>.json. Usage: gs_extract.py N [N ...]   (PNG orders, from png_cache/)
"""
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))


def dense_from_png(n):
    import construct
    import tempfile
    with tempfile.NamedTemporaryFile(suffix=".packed") as t:
        construct.png(n, HERE / "png_cache" / f"Hadamard_{n:04d}.png", t.name)
        raw = np.fromfile(t.name, dtype=np.uint8).reshape(n, (n + 7) // 8)
    return (1 - 2 * np.unpackbits(raw, axis=1, count=n, bitorder="little").astype(np.int8))


def develop(word, a, b):
    """Matrix M[i, j] = word[(j - i) over Z_a x Z_b], word flattened with index j1*b + j2."""
    m = a * b
    i = np.arange(m)
    i1, i2 = i // b, i % b
    d1 = (i1[None, :] - i1[:, None]) % a
    d2 = (i2[None, :] - i2[:, None]) % b
    return word[d1 * b + d2]


def paf_sum(words, a, b):
    tot = np.zeros((a, b), dtype=np.int64)
    for w in words:
        W = w.reshape(a, b).astype(np.int64)
        for s1 in range(a):
            for s2 in range(b):
                tot[s1, s2] += int(np.sum(W * np.roll(np.roll(W, -s1, 0), -s2, 1)))
    return tot


def gs(A, B, C, D):
    R = np.fliplr(np.eye(len(A), dtype=np.int64))
    return np.block([[A, B @ R, C @ R, D @ R],
                     [-B @ R, A, -D.T @ R, C.T @ R],
                     [-C @ R, D.T @ R, A, -B.T @ R],
                     [-D @ R, -C.T @ R, B.T @ R, A]])


def extract(H):
    n = len(H)
    m = n // 4
    blocks = [H[:m, k * m:(k + 1) * m] for k in range(4)]
    cands = [blocks[0]] + [blk[:, ::-1] for blk in blocks[1:]]  # A, B, C, D (X R reverses columns)
    for a in [d for d in range(1, m + 1) if m % d == 0]:
        b = m // a
        words = [c[0].copy() for c in cands]
        if not all(np.array_equal(develop(w, a, b), c) for w, c in zip(words, cands)):
            continue
        A, B, C, D = [develop(w, a, b).astype(np.int8) for w in words]
        Rr = lambda X: X[:, ::-1]
        lay = [[A, Rr(B), Rr(C), Rr(D)], [-Rr(B), A, -Rr(D.T), Rr(C.T)],
               [-Rr(C), Rr(D.T), A, -Rr(B.T)], [-Rr(D), -Rr(C.T), Rr(B.T), A]]
        if not all(np.array_equal(lay[i][j], H[i * m:(i + 1) * m, j * m:(j + 1) * m])
                   for i in range(4) for j in range(4)):
            continue
        tot = paf_sum(words, a, b)
        if tot[0, 0] == 4 * m and np.count_nonzero(tot) == 1:
            return a, b, words
    return None


def main():
    out = HERE / "gs_words"
    out.mkdir(exist_ok=True)
    recipes = json.loads((HERE / "math74_recipes.json").read_text())
    for n in map(int, sys.argv[1:]):
        H = dense_from_png(n)
        r = extract(H)
        if r is None:
            print(n, "NO-GS", recipes.get(str(n)))
            continue
        a, b, words = r
        rec = {"order": n, "m": n // 4, "group": [a, b] if a > 1 else [n // 4],
               "group_note": "Z_a x Z_b, word index j1*b + j2" if a > 1 else "cyclic Z_m",
               "layout": "Sage GS: [[A,BR,CR,DR],[-BR,A,-D^T R,C^T R],[-CR,D^T R,A,-B^T R],[-DR,-C^T R,B^T R,A]]",
               "source": "extracted from math74 PNG (matrix verified exact by mhcheck)",
               "recipe": recipes.get(str(n)),
               "words": ["".join("+" if v > 0 else "-" for v in w) for w in words],
               "paf_check": "sum of periodic autocorrelations = 4m at 0, 0 elsewhere (integer, gs_extract.py)"}
        (out / f"{n}.json").write_text(json.dumps(rec, indent=1) + "\n")
        print(n, "GS", rec["group"])


if __name__ == "__main__":
    main()

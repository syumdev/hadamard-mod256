"""Paley blocks x T-matrices (Seberry-Yamada 1990, Theorem 4; route documented in K. Kumar,
github.com/vatskishan03/Hadamard hadamard/PALEY_BLOCKS.md), streamed as packed rows.

1. q = 4s - 1 = 3 mod 8 prime power, s odd. Paley's skew-Hadamard matrix H = I + C of order q+1 on
   PG(1,q) with points z_i = g^i (g primitive in GF(q^2)) has C[i,j] = (-1)^i e'(j-i) (see cw.turyn_wt).
   Multiplication by g^4 permutes the points in four orbits {i = a mod 4}; listing each orbit along
   g^4 and applying the signs E(4r+a) = (-1)^r makes E H E a 4x4 array of circulant s x s blocks N_ab
   (checked here: every block is rebuilt from its first row and compared with the original rows).
2. A_j = sum_k T_k (x) N_kj over Z_t x Z_s; sum_j A_j A_j^T = 4stI because block rows of EHE are
   orthogonal. The A_j are group-developed over the abelian group Z_t x Z_s, so the Goethals-Seidel
   array with the full back-diagonal R gives H(4st).
Ingredients are checked (T-matrices exactly; sum of periodic autocorrelations of the A_j over
Z_t x Z_s exactly via integer convolution); the output is judged only by mhcheck.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path

import numpy as np
import sympy as sp

import cw
from construct import factor_prime_power, write_rows

HERE = Path(__file__).resolve().parent


def need(c, msg):
    if not c:
        raise ValueError(msg)


def paley_e(q):
    """e[k] = chi_q(E(k)), k = 0..q, for the PG(1,q) parametrisation by a primitive g of GF(q^2)."""
    p, k = factor_prime_power(q)
    F = cw.Ext(p, 2 * k)
    Q2 = q * q - 1
    primes = list(sp.factorint(Q2))
    g = next(tuple(c) for c in itertools.product(range(p), repeat=2 * k)
             if any(c) and all(F.pow(tuple(c), Q2 // r) != F.one() for r in primes))
    u = F.pow(g, q - 1)
    epsi = F.pow(g, Q2 - (q + 1) // 2)
    one = F.one()
    minus_one = tuple([p - 1] + [0] * (2 * k - 1))
    e = np.zeros(q + 1, dtype=np.int64)
    gk, uk = one, one
    for kk in range(q + 1):
        E = F.mul(F.mul(gk, F.sub(uk, one)), epsi)
        if any(E):
            c = F.pow(E, (q - 1) // 2)
            need(c in (one, minus_one), "E(k) not in GF(q)")
            e[kk] = 1 if c == one else -1
        gk, uk = F.mul(gk, g), F.mul(uk, u)
    return e, {"p": p, "k": k, "modulus_low_first": F.mod, "primitive": list(g)}


def H_rows(e, q, rows):
    """Rows `rows` of H = I + C on PG(1,q), C[i,j] = (-1)^i e'(j-i)."""
    m = q + 1
    j = np.arange(m)
    out = []
    for i in rows:
        d = j - i
        r = np.where(d >= 0, e[d % m], -e[d % m]) * (1 if i % 2 == 0 else -1)
        r[i] += 1
        out.append(r)
    return np.array(out)


def paley_blocks(q):
    s = (q + 1) // 4
    need(q % 8 == 3 and factor_prime_power(q), f"q = {q} is not a prime power = 3 mod 8")
    e, info = paley_e(q)
    E = np.where(np.arange(s) % 2 == 0, 1, -1)
    # first rows of N_ab: N_ab[0, r'] = E(0) E(r') H[a, 4r'+b]
    top = H_rows(e, q, range(4))
    N = [[cw.circ(E * top[a, b::4]) for b in range(4)] for a in range(4)]
    # check circulance against independently computed rows r = 1, s//2, s-1 of every orbit
    for r in sorted({1, s // 2, s - 1}):
        rows = H_rows(e, q, [4 * r + a for a in range(4)])
        for a in range(4):
            for b in range(4):
                need(np.array_equal(E[r] * E * rows[a, b::4], N[a][b][r]), "Paley block not circulant")
    for a in range(4):
        for b in range(4):
            need(np.isin(N[a][b], [-1, 1]).all(), "Paley block alphabet")
    return N, {"q": q, "s": s, **info}


def build(n, out, option=None):
    t, s = option
    need(4 * s * t == n, "4st != n")
    q = 4 * s - 1
    X, tprov = cw.t_matrices(t)
    N, pinfo = paley_blocks(q)
    A = [sum(np.kron(X[k], N[k][j]) for k in range(4)) for j in range(4)]
    m = s * t
    need(all(np.isin(a, [-1, 1]).all() for a in A), "A_j not binary")
    # A_j are developed over Z_t x Z_s: check sum of periodic autocorrelations of the first rows.
    words = [a[0].reshape(t, s) for a in A]
    # exact integer periodic autocorrelation via full shifts (t, s small enough: m <= ~12000)
    paf = np.zeros((t, s), dtype=np.int64)
    for w in words:
        W = w.astype(np.int64)
        for dx in range(t):
            Wx = np.roll(W, -dx, axis=0)
            # correlation along the s axis for all dy at once using circulant structure
            for dy in range(s):
                paf[dx, dy] += int(np.sum(W * np.roll(Wx, -dy, axis=1)))
    need(paf[0, 0] == 4 * m and np.count_nonzero(paf) == 1, "sum of PAF over Z_t x Z_s is not 4m at 0 and 0 elsewhere")
    # A_j must be developed over Z_t x Z_s from its first row
    for a, w in zip(A, words):
        for r in (1, m // 2, m - 1):
            x, y = divmod(r, s)
            need(np.array_equal(a[r].reshape(t, s), np.roll(np.roll(w, x, 0), y, 1)), "A_j not group-developed")
    A8 = [a.astype(np.int8) for a in A]
    Ra = lambda M: M[:, ::-1]
    with open(out, "wb") as f:
        Am, Bm, Cm, Dm = A8
        blocks = [[Am, Ra(Bm), Ra(Cm), Ra(Dm)],
                  [-Ra(Bm), Am, -Ra(Dm.T), Ra(Cm.T)],
                  [-Ra(Cm), Ra(Dm.T), Am, -Ra(Bm.T)],
                  [-Ra(Dm), -Ra(Cm.T), Ra(Bm.T), Am]]
        for br in blocks:
            for lo in range(0, m, 512):
                write_rows(f, np.concatenate([b[lo:lo + 512] for b in br], axis=1))
    return {"method": "paley-blocks x T-matrices (Seberry-Yamada Thm 4) + Goethals-Seidel", "t": t, "s": s,
            "T_source": tprov, "paley": pinfo,
            "gs_group": f"Z_{t} x Z_{s}", "gs_words": ["".join("+" if v > 0 else "-" for v in a[0]) for a in A]}

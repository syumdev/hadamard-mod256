"""Lexicographic character inflation (Round 12; UNIVERSAL256_PROOF.md 5.5), fresh driver.

lex1:  K = Q (x) W + (A - Q) (x) J_p on G = F_a x F_b, a, b == 3 (mod 4) prime powers,
       p = ab == 1 (mod 256), W = I + D_1 (lexicographic skew character word, inner factor b).
       Q: a weighing matrix of order t, weight w (conference matrices of order q+1 from the
       quadratic character of F_q, q in a documented list), with w(b+1) == s (mod 256),
       s = N - t(p-1).  The seed of order s is a Paley I/II matrix or, if s is not a Paley
       order, a single-group GS seed found *in this run* by fam_cyclo (no saved masks).
       The corner is found with the archived randomized corner() from Round 12 solve.py
       (rng seed 256), which needs the nonzero signs of Q to occur in the seed.
amic:  t = 16, p = 129 = 3*43: M = J(x)A0 + 2 I(x)B0, N = X(x)A0 with A0 A0^T = 4I,
       B0 B0^T = 7I, A0 B0^T = B0 A0^T found by the archived self-contained DFS amicable.search
       (B0 = skew(8) - I); applicable when 32 + 43*4 == s (mod 256) and s = N - 2048 is Paley.
Every candidate is re-checked here at every local shift (rows and columns) before it is
written, then rebuilt and judged by mhcheck.
"""
from __future__ import annotations

import sys
import time
from pathlib import Path

import numpy as np
import sympy as sp

ARCH = Path(__file__).resolve().parents[1] / "archived"
sys.path.insert(0, str(ARCH))
M256 = 256


def need(x, msg):
    if not bool(x):
        raise ValueError(msg)


def chi_vec(q):
    return np.array([0] + [1 if pow(j, (q - 1) // 2, q) == 1 else -1 for j in range(1, q)], dtype=np.int64)


def conference(q):
    """Conference matrix of order q+1 (weight q) from F_q; symmetric for q==1, skew-type for q==3 mod 4."""
    import base
    if sp.isprime(q):
        v = np.arange(q)
        X = chi_vec(q)[(v[None, :] - v[:, None]) % q]
    elif q == 9:
        d9, c9, _ = base.group(9)
        X = np.where(c9[d9] == 0, 0, np.where(c9[d9] == 1, 1, -1))
    else:
        raise ValueError(q)
    B = np.ones((q + 1, q + 1), dtype=np.int64)
    B[0, 0] = 0
    if q % 4 == 3:
        B[1:, 0] = -1
    B[1:, 1:] = X
    need(np.array_equal(B @ B.T, q * np.eye(q + 1, dtype=np.int64)), "conference Gram")
    return B


Q_LIST = [3, 5, 7, 9, 11, 13, 17, 19, 23]   # weighing matrices: conference of order q+1


def lex_word(a, b):
    """W = I + D_1 on F_a x F_b (lexicographic skew character), with group index tables."""
    import base
    p = a * b
    da, ca, ra = base.group(a); db, cb, rb = base.group(b)
    chi = lambda c: np.where(c == 0, 0, np.where(c == 1, 1, -1))  # noqa: E731
    D = np.where(ca[:, None] != 0, chi(ca)[:, None], chi(cb)[None, :]).ravel()
    idx = (da[:, None, :, None] * b + db[None, :, None, :]).reshape(p, p)
    rev = (ra[:, None] * b + rb).ravel()
    need(np.array_equal(D, -D[rev]) and D.sum() == 0, "skew word")
    W = D.copy(); W[0] = 1
    return W, idx


def lex_options(N):
    """(a, b, p, t, q, w, s) with w(b+1) == s (mod 256), in a fixed order."""
    out = []
    for p in range(257, N, 256):
        for a in sp.divisors(p):
            b = p // a
            if a < 3 or b < 3 or a % 4 != 3 or b % 4 != 3:
                continue
            if any(len(sp.factorint(x)) != 1 for x in (a, b)):
                continue
            if any(not sp.isprime(x) and x not in (9, 25, 27) for x in (a, b)):
                continue
            for q in Q_LIST:
                t = q + 1
                s = N - t * (p - 1)
                if s < 2 * t or s % 4:
                    continue
                if (q * (b + 1) - s) % M256 == 0:
                    out.append((a, b, p, t, q, q, s))
    return out


def seed_matrix(s, log=print, cyclo_budget=120):
    import base
    if sp.isprime(s - 1) and (s - 1) % 4 == 3:
        return base.paley(s, "I", s - 1), dict(kind="Paley I", q=s - 1)
    if s % 2 == 0 and sp.isprime(s // 2 - 1) and (s // 2 - 1) % 4 == 1:
        return base.paley(s, "II", s // 2 - 1), dict(kind="Paley II", q=s // 2 - 1)
    import fam_cyclo
    from groups import words
    r = fam_cyclo.discover(s, cyclo_budget, log=lambda *x: None)
    if not r or not r.get("masks"):
        return None, None
    sch = tuple(tuple(x) for x in r["scheme"])
    if len(sch) != 1:
        return None, None  # base.array assumes a single cyclic factor ordering; keep it simple
    W = words(sch, r["masks"])
    q = s // 4
    x = np.arange(q)
    idx = (x[None, :] - x[:, None]) % q
    H = base.array([w[idx].astype(np.int8) for w in W], (-x) % q)
    return H, dict(kind="cyclotomic GS seed (found in this run)", scheme=r["scheme"], masks=r["masks"])


def apply_corner(H, rec, t):
    s = len(H)
    rows, cols, rs, cs = [rec[k] for k in ["rows", "cols", "rs", "cs"]]
    H = H.copy()
    H[rows] *= np.array(rs, dtype=np.int8)[:, None]
    H[:, cols] *= np.array(cs, dtype=np.int8)[None, :]
    H = H[np.ix_(rows + [i for i in range(s) if i not in set(rows)], cols + [i for i in range(s) if i not in set(cols)])]
    return H, H[:t, :t].astype(np.int64)


def lex1_patch(H, Q, a, b, rec):
    """Return (K[p,t,t], A, Hc, idx) after all exact local checks (rows and columns)."""
    t = len(Q); s = len(H)
    W, idx = lex_word(a, b)
    p = a * b
    Hc, A = apply_corner(H, rec, t)
    need(np.all((Q == 0) | (Q == A)), "corner signs")
    K = np.repeat(A[None], p, axis=0)
    ii, jj = np.nonzero(Q)
    K[:, ii, jj] = W[:, None] * Q[ii, jj]
    need(np.all(abs(K) == 1) and np.all((K.sum(0) - A) % M256 == 0), "binary and constant")
    I = np.eye(t, dtype=np.int64)
    for T, A0 in [(K, A), (K.transpose(0, 2, 1), A.T)]:
        for j in range(p):
            G = np.einsum("gik,gjk->ij", T, T[idx[j]])
            tar = A0 @ A0.T - s * I + (s * I if j == 0 else 0)
            need(np.all((G - tar) % M256 == 0), "Gram shift " + str(j))
    return K, A, Hc, idx


def discover_lex(N, budget, tries=30000, log=print):
    import solve  # archived Round 12 corner search (randomized, rng seed 256); code only
    t0 = time.monotonic()
    opts = lex_options(N)
    tried = []
    for a, b, p, t, q, w, s in opts:
        if time.monotonic() - t0 > budget:
            tried.append("TIMEOUT"); break
        H, sinfo = seed_matrix(s, log)
        if H is None:
            tried.append((a, b, t, s, "no seed")); continue
        Q = conference(q)
        try:
            rec = solve.corner(H, Q, tries=tries)
        except ValueError:
            tried.append((a, b, t, s, f"no corner in {tries}")); continue
        lex1_patch(H, Q, a, b, rec)
        return dict(order=N, family="lexicographic inflation", a=a, b=b, p=p, t=t, q=q, s=s, seed=sinfo, corner=rec,
                    tried=[str(x) for x in tried])
    return dict(order=N, family="lexicographic inflation", result=None, tried=[str(x) for x in tried],
                options=len(opts))


def amicable_pair():
    import amicable
    B = amicable.skew(8)
    A = amicable.search(B, 4)
    need(A is not None, "amicable search failed")
    return np.array(A), np.array(B)


def amic_coeffs(A0, B0):
    X = np.array([[0, 1], [1, 0]]); J = np.array([[0, 1], [-1, 0]])
    return np.kron(J, A0) + 2 * np.kron(np.eye(2, dtype=int), B0), np.kron(X, A0)


def discover_amicable(N, budget, tries=10000, log=print):
    import solve
    t, p = 16, 129
    s = N - t * (p - 1)
    if s < 32 or (32 + 43 * 4 - s) % M256:
        return None
    try:
        H = solve.seed(s)       # Paley I / II only (classical rule)
    except ValueError:
        return dict(order=N, family="amicable inflation", result=None, info=f"seed {s} not Paley")
    A0, B0 = amicable_pair()
    Mc, Nc = amic_coeffs(A0, B0)
    S = np.sign(Mc)
    try:
        rec = solve.corner(H, S, tries=tries)
    except ValueError:
        return dict(order=N, family="amicable inflation", result=None, info=f"no corner in {tries}")
    return dict(order=N, family="amicable inflation", s=s, A0=A0.tolist(), B0=B0.tolist(), corner=rec,
                note="A0,B0 recomputed by archived amicable.search (DFS, deterministic)")

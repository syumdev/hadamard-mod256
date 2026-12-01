"""Later-round families (Rounds 7, 9-12, 3) for the fresh discovery workspace.

Every function takes only the target order N (plus documented bounds) unless it is called in
guided mode, where the caller supplies the extra parameters recorded in the attempt log.
Archived *code* is imported from discovery/archived/ (unchanged copies, see PROVENANCE.txt);
no archived data file is opened (enforced by sandbox.py).
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
import sympy as sp

ARCH = Path(__file__).resolve().parents[1] / "archived"
BIN = Path(__file__).resolve().parents[1] / "bin"
sys.path.insert(0, str(ARCH))


# ------------------------------------------------------------------------------------------
# Weighted conference inflation (Round 9; Round 10 for the order-126 seed).
# N = 2*(s + 32*64), conference seed from q = s-1 (prime == 1 mod 4, or q = 125), sparse
# octonion-weighted patch at p = 65, t = 32 chosen deterministically by layout(k).
# Corner: archived randomized find_corner (seed 256, <= tries), then archived CSP corner.cpp
# (seed corners of order <= 128 only).

def conference_params(N):
    import conference_4348 as cv
    if N % 2:
        return None
    s = N // 2 - cv.t * (cv.p - 1)
    if s < 2 * cv.t + 2:
        return None
    q = s - 1
    if not ((sp.isprime(q) and q % 4 == 1) or q == 125):
        return None
    k = ((s - 2) // 4) % 32
    if cv.layout(k) is None:
        return None
    return s, q, k


def corner_csp(C, B, timeout):
    n, h = len(C), len(B)
    lines = [str(n), str(h)] + [str(int(x)) for x in C.ravel()] + [str(int(x)) for x in B.ravel()]
    with tempfile.TemporaryDirectory() as td:
        p = subprocess.run([str(BIN / "corner")], input="\n".join(lines) + "\n", capture_output=True, text=True,
                           timeout=timeout, cwd=td)
    out = [tuple(map(int, l.split())) for l in p.stdout.splitlines() if l.strip()]
    if len(out) != 2 * h:
        return None, p.stderr[-200:]
    rows, rs = [x for x, _ in out[:h]], [y for _, y in out[:h]]
    cols, cs = [x for x, _ in out[h:]], [y for _, y in out[h:]]
    return dict(rows=rows, row_signs=rs, cols=cols, signs=cs, method="corner.cpp CSP"), p.stderr[-200:]


def discover_conference(N, budget, tries=3000, log=print):
    import conference_4348 as cv
    par = conference_params(N)
    if not par:
        return None
    s, q, k = par
    t0 = time.monotonic()
    w, Es, B = cv.active(k)
    C = cv.conference(q)
    rec = None
    a = cv.find_corner(C.copy(), B, tries=tries)
    if a is not None:
        rows, cols, sg, tr = a
        rec = dict(rows=rows, cols=cols, signs=sg, attempt=tr, method=f"find_corner seed 256 tries<={tries}")
    elif s <= 128:
        rec, info = corner_csp(C, B, max(5, budget - (time.monotonic() - t0)))
    if rec is None:
        return dict(order=N, family="weighted conference inflation", result=None, s=s,
                    info=f"no corner: find_corner tries={tries}" + (", CSP failed" if s <= 128 else ""))
    rec.update(N=N, s=s)
    cv.verify(dict(rec), False)  # every local shift Gram (mod 128), seed signs, parity
    return dict(order=N, family="weighted conference inflation", cert=rec, layout_k=k, seed_q=q)


# ------------------------------------------------------------------------------------------
# Octonion / quaternion eight-generator inflation (Round 7): K = sum_i E_i (x) W_i with
# symmetric product-character words, all sums in {1,129} with an even number of 129, and
# sum_i C_i == t - s (mod 256).  Fresh implementation of the archived meet-in-the-middle idea:
# combinations with replacement of h = t/2 words on each side.

def _oct_catalog(a, b):
    import rediscover as rd
    import itertools as it
    p = a * b
    C = np.stack([np.kron(rd.table(a, i), rd.table(b, j)) for i, j in it.product(range(3), repeat=2)])
    w = np.diag(C[0])
    neg = [3 * (0 if i == 0 else 3 - i if a % 4 == 3 else i) + (0 if j == 0 else 3 - j if b % 4 == 3 else j)
           for i, j in it.product(range(3), repeat=2)]
    D = {}
    for m in range(512):
        if any((m >> i & 1) != (m >> neg[i] & 1) for i in range(9)):
            continue  # symmetric words only
        v = 1 - 2 * ((m >> np.arange(9)) & 1)
        r = int(v @ w) % 256
        if r not in (1, 129):
            continue
        sig = tuple(int(x) for x in ((v @ C @ v)[1:] - p) // 4 % 64)
        D.setdefault((r // 128, sig), m)
    return D


def discover_octonion(N, budget, ts=(8, 4), max_words=100, log=print):
    import itertools as it
    import fam_patch
    import rediscover as rd
    t0 = time.monotonic()
    for t in ts:
        for p in range(129, N // t + 1, 128):
            if time.monotonic() - t0 > budget:
                return dict(order=N, family="octonion inflation", result=None, info="TIMEOUT")
            s = N - t * (p - 1)
            typ = rd.seed(s)
            if not typ:
                continue
            for a, b in fam_patch.factorizations(p):
                D = _oct_catalog(a, b)
                A = list(D)
                if not A or len(A) > max_words:
                    continue
                h = t // 2
                target = (t - N - t * p) // 4 % 64
                Q = {}
                for ix in it.combinations_with_replacement(range(len(A)), h):
                    par = sum(A[i][0] for i in ix) % 2
                    sig = tuple(sum(A[i][1][j] for i in ix) % 64 for j in range(8))
                    Q.setdefault((par, sig), ix)
                for (par, sig), ix in Q.items():
                    need = (par, tuple((target - x) % 64 for x in sig))
                    if need in Q:
                        idx = ix + Q[need]
                        return dict(order=N, family="octonion inflation",
                                    cert=dict(N=N, s=s, seed=list(typ), t=t, p=p, a=a, b=b,
                                              masks=[D[A[i]] for i in idx], row_sums=[1 + 128 * A[i][0] for i in idx]))
    return dict(order=N, family="octonion inflation", result=None, info="no patch/seed within bounds")


def guided(n, g, log):
    fam = g["family"]
    if fam == "conference":
        r = discover_conference(n, g.get("budget", 600), tries=g.get("tries", 3000), log=log)
    elif fam == "complex":
        r = discover_complex(n, g.get("budget", 600), run_dir=g.get("_run"), log=log)
    elif fam == "quaternion":
        r = discover_quat(n, g.get("budget", 1200), tbudget=g.get("tbudget", 20000), log=log)
    elif fam == "weighted":
        r = discover_weighted(n, g.get("budget", 1800), max_e=g.get("max_e", 4), log=log)
    elif fam == "octonion":
        r = discover_octonion(n, g.get("budget", 600), ts=tuple(g.get("ts", (8, 4))), log=log)
    else:
        raise SystemExit(f"guided family {fam} not implemented")
    if r is None:
        return [dict(result=None, info="family parameters not applicable")]
    if r.get("cert") or r.get("T"):
        r["discovery"] = dict(level="guided", guidance=g)
    return [r]


# ------------------------------------------------------------------------------------------
# Complex fourth-root inflation (Round 11): U = C + iI from a symmetric conference seed of
# order s (q = s-1 prime == 1 mod 4), t = 16, p = 65, Gaussian coefficient M = M0 + F, N = iP1
# with (14 + 8*13) == 118 == s (mod 128); order 2*(s + 16*64).  F is found by the archived
# coefficient_csp.cpp from an input regenerated here from the README formulas (the archived
# coeff_input.txt is not read); the seed embedding by the archived deterministic corner DFS.

def complex_coeff_input():
    I = np.eye(2, dtype=np.int64); X = np.array([[0, 1], [1, 0]]); Z = np.diag([1, -1]); J = np.array([[0, 1], [-1, 0]])
    H = np.array([[1, 1], [1, -1]]); H4 = np.kron(H, H); I4 = np.eye(4, dtype=np.int64)
    P0 = np.kron(-np.kron(X, I) - np.kron(Z, X), H4)
    P1 = np.kron(np.kron(J, I) + np.kron(Z, J), H4)
    Z0 = np.kron(np.kron(Z, Z), I4)
    M0r, M0i = P0 - Z0, np.eye(16, dtype=np.int64)
    Nr, Ni = np.zeros((16, 16), dtype=np.int64), P1
    lines = [" ".join(f"{int(a)} {int(b)}" for a, b in zip(M0r[i], M0i[i])) for i in range(16)]
    lines += [" ".join(f"{int(a)} {int(b)}" for a, b in zip(Nr[i], Ni[i])) for i in range(16)]
    return "\n".join(lines) + "\n"


def complex_coefficients(run_dir: Path, timeout=1800):
    sol = run_dir / "coeff_solution.txt"
    if not sol.exists():
        with tempfile.TemporaryDirectory() as td:
            p = subprocess.run([str(BIN / "coefficient_csp")], input=complex_coeff_input(), capture_output=True,
                               text=True, timeout=timeout, cwd=td)
        rows = [l for l in p.stdout.splitlines() if l.strip()]
        if len(rows) != 16:
            return None, p.stderr[-300:]
        sol.write_text("\n".join(rows) + "\n")
    return np.loadtxt(sol, dtype=np.int64).reshape(16, 16, 2), "ok"


def discover_complex(N, budget, run_dir=None, log=print):
    import verify_236 as cx
    if N % 2:
        return None
    s = N // 2 - cx.t * (cx.p - 1)
    if s < 40 or s % 128 != 118 or not (sp.isprime(s - 1) and (s - 1) % 4 == 1):
        return None
    run_dir = Path(run_dir or cx.P)
    F, info = complex_coefficients(run_dir, timeout=max(30, budget))
    if F is None:
        return dict(order=N, family="complex inflation", result=None, info="coefficient CSP failed: " + info)
    cx.P = run_dir                      # coeff() reads the FRESH coeff_solution.txt written above
    try:
        rec = cx.run(N, None, False)    # corner DFS + exact local Gram checks, both orientations
    except ValueError as e:
        return dict(order=N, family="complex inflation", result=None, info=str(e))
    return dict(order=N, family="complex inflation", cert=rec, F=F.tolist())


# ------------------------------------------------------------------------------------------
# Quaternion product (Round 3; UNIVERSAL256_PROOF.md 5.1): S(x,y) = T(x) W(y) on Z_p x Z_q,
# gcd(p,q)=1, T a signed-unit quaternion sequence, W four binary words.  Sufficient:
#   a0(t) == 0 (mod 64), b0(u) == 0 (mod 256), a(t).b(u) == 0 (mod 256), t,u != 0.
# T: archived annealer target_t.cpp (rng seed 256) with zero scalar correlation and zero
#    projection of the imaginary defects on a direction v (so a(t).v = 0); W: exhaustive over
#    four masks of one orbit scheme on Z_q (<= 2^(4k) quadruples) requiring b0 == 0 and every
#    b(u) parallel to v (then a.b = 0 exactly).  Combined words are re-checked at every shift.

V_DIRS = [(1, 0, 1), (1, 0, -1), (0, 1, 0), (1, 1, 0), (1, -1, 0), (0, 1, 1), (0, 1, -1), (1, 0, 0), (0, 0, 1)]


def _quat_T(p, v, budget, timeout):
    with tempfile.TemporaryDirectory() as td:
        pr = subprocess.run([str(BIN / "target_t"), str(p), *map(str, v), str(budget)], capture_output=True,
                            text=True, timeout=timeout, cwd=td)
    toks = pr.stdout.split()
    if len(toks) != p:
        return None
    a = np.array(list(map(int, toks)))
    t = np.zeros((p, 4), dtype=np.int64)
    t[np.arange(p), a // 2] = 1 - 2 * (a % 2)
    return t


def _w_quads(q, e, v, max_quads=2 ** 22):
    """All 4-mask combinations on scheme (q,e) with b0 == 0 (mod 256) and b(u) || v."""
    import itertools as it
    from groups import factor_cats
    import product as qp
    c = factor_cats(q, e)
    k = e + 1
    if (1 << k) ** 4 > max_quads * 16:
        return None
    words = 1 - 2 * ((np.arange(1 << k)[:, None] >> c[None, :]) & 1)       # all masks
    reps = [int(np.flatnonzero(c == j)[0]) for j in range(1, k)]
    # pair cross-correlations X[a,b,u] = sum_y w_a(y) w_b(y+u) at representative shifts
    R = np.stack([np.roll(words, -u, axis=1) for u in reps])              # U x masks x q
    X = np.einsum("ay,uby->abu", words, R)
    vv = np.array(v)
    out = []
    n = 1 << k
    for m0 in range(n):
        for m1, m2, m3 in it.product(range(n), repeat=3):
            ms = (m0, m1, m2, m3)
            b0 = sum(X[m, m] for m in ms)
            if np.any(b0 % 256):
                continue
            W = np.stack([words[m] for m in ms], axis=1)
            b = qp.quat_corr(W, True)[reps][:, 1:]                          # U x 3 imaginary
            if np.any(np.cross(b, vv)):
                continue
            out.append(ms)
            if len(out) >= 4:
                return out
    return out


def discover_quat(N, budget, max_p=63, tbudget=20000, log=print):
    import product as qp
    if N % 4:
        return None
    L = N // 4
    t0 = time.monotonic()
    tried = []
    for p in sp.divisors(L):
        q = L // p
        if p < 3 or p > max_p or q < 3 or np.gcd(p, q) != 1 or not sp.isprime(q):
            continue
        for e in sp.divisors(q - 1):
            if e > 5:
                break
            for v in V_DIRS:
                if time.monotonic() - t0 > budget:
                    return dict(order=N, family="quaternion product GS", result=None, tried=tried + ["TIMEOUT"])
                Ws = _w_quads(q, e, v)
                if not Ws:
                    tried.append((p, q, e, v, "no W")); continue
                T = _quat_T(p, v, tbudget, timeout=max(5, budget - (time.monotonic() - t0)))
                if T is None:
                    tried.append((p, q, e, v, "no T")); continue
                from groups import factor_cats
                c = factor_cats(q, e)
                for ms in Ws:
                    W = (1 - 2 * ((np.array(ms)[None, :] >> c[:, None]) & 1)).astype(np.int64)
                    a, b = qp.quat_corr(T, False), qp.quat_corr(W, True)
                    if np.any(a[1:, 0] % 64) or np.any(b[1:, 0] % 256) or np.any((a[1:, 1:] @ b[1:, 1:].T) % 256):
                        continue
                    S = qp.make(T, W)
                    cc = qp.scalar_corr(S)
                    if cc[0] == N and np.all(cc[1:] % 256 == 0):
                        return dict(order=N, family="quaternion product GS", T=T.tolist(), W=W.tolist(), p=p, q=q, e=e,
                                    v=list(v), masks=list(map(int, ms)), tried=[str(x) for x in tried])
                tried.append((p, q, e, v, "T,W incompatible"))
    return dict(order=N, family="quaternion product GS", result=None, tried=[str(x) for x in tried])


# ------------------------------------------------------------------------------------------
# Weighted direct inflation with an arbitrary (nonorthogonal) seed corner (Round 10, 20428):
# Paley II seed of order s, t = 16, p prime == 1 (mod 128), N = s + 16(p-1).  Eight symmetric
# group words W_i on Z_p (cyclotomic index e with -1 in the index-e subgroup), weights
# z_i in {1,2} (coefficients E_i (x) I2 or E_i (x) H2), every row sum == 1 (mod 128) and
#   sum_i z_i (C_i(0) - C_i(u)) == s (mod 256)  for all u != 0.
# The eight terms are found here by exhaustive meet-in-the-middle over multisets of 4+4 terms
# (this replaces the archived MILP direct_weighted.py, which depends on the missing
# round8/search.py); the corner by the archived randomized search() (rng seed 20428).

def _weighted_terms(p, e, s, want=24):
    import itertools as it
    from groups import factor_cats, factor_tables
    c = factor_cats(p, e)
    if not np.array_equal(c, c[(-np.arange(p)) % p]):
        return []
    k = e + 1
    T = factor_tables(p, e)[1:]
    cnt = np.bincount(c, minlength=k)
    terms = []
    for m in range(1 << k):
        v = 1 - 2 * ((m >> np.arange(k)) & 1)
        r = int(v @ cnt)
        if r % 128 != 1:
            continue
        cu = np.array([int(v @ t @ v) for t in T])
        for z in (1, 2):
            terms.append((z, m, tuple(int(x) for x in (z * (p - cu)) % 256), (r % 256) // 128))
    if not terms:
        return []
    half = {}
    for combo in it.combinations_with_replacement(range(len(terms)), 4):
        sig = tuple(sum(terms[i][2][j] for i in combo) % 256 for j in range(e))
        par = sum(terms[i][3] for i in combo) % 2
        half.setdefault((sig, par), []).append(combo)
    target = tuple([s % 256] * e)
    sols = []
    for (sig, par), lst in half.items():
        need = (tuple((t - x) % 256 for t, x in zip(target, sig)), par)   # even number of 129-terms
        if need in half:
            lst2 = sorted(half[need], key=lambda cb: sum(terms[i][0] for i in cb))[:3]
            for a in sorted(lst, key=lambda cb: sum(terms[i][0] for i in cb))[:3]:
                for b in lst2:
                    sols.append(sorted(terms[i][:2] for i in a + b))
    # sparsest coefficient supports first (fewest weight-2 terms); deterministic order
    uniq = sorted({tuple(x) for x in sols}, key=lambda x: (sum(z for z, _ in x), x))
    return [list(x) for x in uniq[:want]]


def discover_weighted(N, budget, max_e=4, tries=10000, log=print):
    import verify_direct_weighted as vw
    t0 = time.monotonic()
    tried = []
    for p in range(129, N // 16 + 2, 128):
        if not sp.isprime(p):
            continue
        s = N - 16 * (p - 1)
        q = s // 2 - 1
        if s < 34 or s % 2 or not (sp.isprime(q) and q % 4 == 1):
            continue
        g = int(sp.primitive_root(p))
        for e in sp.divisors(p - 1):
            if e > max_e:
                break
            if time.monotonic() - t0 > budget:
                return dict(order=N, family="weighted direct inflation", result=None, tried=tried + ["TIMEOUT"])
            for terms in _weighted_terms(p, e, s):
                rec = dict(N=N, s=s, p=p, t=16, qs=[1, p], es=[1, e], gs=[1, g], terms=[list(x) for x in terms])
                try:
                    vw.factors(rec)
                    rec = vw.search(dict(rec), tries=tries)
                    vw.verify(dict(rec), False)
                except ValueError as ex:
                    tried.append((p, e, str(ex)[:60])); continue
                return dict(order=N, family="weighted direct inflation", cert=rec, tried=[str(x) for x in tried])
            tried.append((p, e, "no term set / all failed"))
    return dict(order=N, family="weighted direct inflation", result=None, tried=[str(x) for x in tried])

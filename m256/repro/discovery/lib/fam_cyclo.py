"""Single-group Goethals-Seidel search on Z_L, L = n/4 (fresh implementation).

Family definition: four binary words on Z_L, constant on the categories of an orbit
partition scheme (groups.py), whose combined periodic autocorrelation is 0 mod 256 at
every nonzero shift.  The GS array then gives MH_256(4L) (UNIVERSAL256_PROOF.md 5.1, one
group).  This covers the initial quadratic-character and product-character quadruples
(index 2 / (2,2)), the single-group Round 1 entries, the Round 4/5 higher-index entries
and the Round 7 product-orbit entries as special cases of the same equation.

Search space for a scheme with k categories: 2^(k-1) masks per word (zero-category sign
fixed, since negating a word does not change its autocorrelation), deduplicated by the
correlation signature mod 256; exhaustive meet-in-the-middle over all unordered pairs of
signatures when S(S+1)/2 <= max_pairs.  Larger schemes are handed to the recovered
archived filtered.cpp (bounded randomized prefix matching, fixed RNG seed) if enabled.
"""
from __future__ import annotations

import itertools as it
import os
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
import sympy as sp

from groups import M, cats, counts, exact_check, mitm4, ncat, scheme_size, shift_tables, signatures, words

BIN = Path(__file__).resolve().parents[1] / "bin"


def schemes_for(L: int, max_cat: int):
    """All orbit schemes on Z_L (squarefree L, distinct prime factors) with <= max_cat categories,
    ordered by number of categories."""
    f = sp.factorint(L)
    if any(v > 1 for v in f.values()):
        return []
    qs = sorted(f)
    out = []
    for es in it.product(*[sp.divisors(q - 1) for q in qs]):
        sch = tuple(zip(qs, map(int, es)))
        k = ncat(sch)
        if 3 <= k <= max_cat:
            out.append(sch)
    out.sort(key=lambda s: (ncat(s), s))
    return out


def search_scheme(sch, max_pairs):
    masks, r, corr = signatures(sch, fix_zero=True)
    m = scheme_size(sch)
    sig = corr % M
    uniq, ind = np.unique(sig, axis=0, return_index=True)
    hit = mitm4(uniq, np.zeros(uniq.shape[1], dtype=np.int64), M, max_pairs=max_pairs)
    if hit is None:
        return None, len(uniq)
    ms = [int(masks[ind[x]]) for x in hit]
    return ms, len(uniq)


def parts_text(sch) -> str:
    """Input record for filtered.cpp: 'p e', category counts, d, d joint tables."""
    k = ncat(sch)
    T = shift_tables(sch)
    lines = [f"{scheme_size(sch)} {k - 1}", " ".join(map(str, counts(sch))), str(len(T))]
    lines += [" ".join(map(str, t.ravel())) for t in T]
    return "\n".join(lines) + "\n"


def run_filtered(sch, trials: int, timeout: float):
    exe = BIN / "filtered"
    if not exe.exists():
        raise FileNotFoundError(exe)
    with tempfile.TemporaryDirectory() as td:  # cwd holds nothing but stdin/stdout
        p = subprocess.run([str(exe), str(trials)], input=parts_text(sch), capture_output=True, text=True,
                           timeout=timeout, cwd=td)
    for line in p.stdout.splitlines():
        v = line.split()
        if len(v) == 6:
            return [int(x) for x in v[2:]], p.stderr[-400:]
    return None, p.stderr[-400:]


def discover(n: int, budget: float, max_cat=13, max_pairs=12_000_000, cpp_trials=0, cpp_max_cat=23, log=print):
    if n % 4:
        return None
    L = n // 4
    t0 = time.monotonic()
    tried = []
    for sch in schemes_for(L, max(max_cat, cpp_max_cat if cpp_trials else 0)):
        if time.monotonic() - t0 > budget:
            tried.append(("TIMEOUT", None))
            break
        k = ncat(sch)
        try:
            if k <= max_cat:
                ms, S = search_scheme(sch, max_pairs)
                how = "numpy-mitm"
            elif cpp_trials:
                if k - 1 > 22 or len(shift_tables(sch)) > 16:
                    continue
                left = budget - (time.monotonic() - t0)
                ms, S = run_filtered(sch, cpp_trials, max(1.0, left))
                how = f"filtered.cpp trials={cpp_trials}"
            else:
                continue
        except OverflowError as e:
            tried.append((sch, f"skip: {e}"))
            continue
        except subprocess.TimeoutExpired:
            tried.append((sch, "TIMEOUT"))
            break
        tried.append((sch, how, S if not isinstance(S, str) else None, ms is not None))
        log(f"  cyclo {n} scheme={sch} cats={k} {how} -> {'SAT' if ms else 'UNSAT'}")
        if ms:
            W = words(sch, ms)
            vals = exact_check(W, M, expect=0)
            return dict(order=n, family="cyclotomic GS", scheme=[list(x) for x in sch], masks=ms,
                        nonzero_correlations=vals, method=how, tried=[str(t) for t in tried])
    return dict(order=n, family="cyclotomic GS", result=None, tried=[str(t) for t in tried])


# ---------------------------------------------------------------------------------------------
# Four-row bordered GS (UNIVERSAL256_PROOF.md 5.2, Round 2 README): words of length m = n/4 - 1
# with combined nonzero-shift autocorrelation == -4 and row sums == (2,0,0,0) (mod 256).

def search_border_scheme(sch, max_pairs):
    masks, r, corr = signatures(sch, fix_zero=True)
    m = scheme_size(sch)
    full = (1 << ncat(sch)) - 1
    rr = r % M
    A = np.flatnonzero(rr == 0)
    B = np.flatnonzero((rr == 2) | (rr == M - 2))
    if not len(A) or not len(B):
        return None, (len(A), len(B))
    bm = np.where(rr[B] == 2, masks[B], masks[B] ^ full)       # negate words with sum -2
    sa, ia = np.unique(corr[A] % M, axis=0, return_index=True)
    sb, ib = np.unique(corr[B] % M, axis=0, return_index=True)
    if len(sa) * (len(sa) + 1) // 2 > max_pairs or len(sa) * len(sb) > max_pairs:
        raise OverflowError(f"A={len(sa)} B={len(sb)}")
    d = sa.shape[1]
    i, j = np.triu_indices(len(sa))
    P = ((sa[i] + sa[j]) % M).astype(np.uint8)
    bi, aj = np.meshgrid(np.arange(len(sb)), np.arange(len(sa)), indexing="ij")
    bi, aj = bi.ravel(), aj.ravel()
    Q = ((-4 - sb[bi] - sa[aj]) % M).astype(np.uint8)
    vt = np.dtype((np.void, d))
    kp = np.ascontiguousarray(P).view(vt).ravel(); kq = np.ascontiguousarray(Q).view(vt).ravel()
    order = np.argsort(kp, kind="stable"); ks = kp[order]
    loc = np.minimum(np.searchsorted(ks, kq), len(ks) - 1)
    hit = np.flatnonzero(ks[loc] == kq)
    if not len(hit):
        return None, (len(sa), len(sb))
    h = int(hit[0]); pidx = int(order[loc[h]])
    ms = [int(bm[ib[bi[h]]]), int(masks[A][ia[aj[h]]]), int(masks[A][ia[i[pidx]]]), int(masks[A][ia[j[pidx]]])]
    return ms, (len(sa), len(sb))


def check_border(sch, ms):
    W = words(sch, ms)
    if not np.all((W.sum(axis=1) - np.array([2, 0, 0, 0])) % M == 0):
        raise ValueError("border row sums")
    return exact_check(W, M, expect=-4)


def discover_border(n, budget, max_cat=18, max_pairs=12_000_000, log=print):
    if n % 4:
        return None
    m = n // 4 - 1
    t0 = time.monotonic()
    tried = []
    for sch in schemes_for(m, max_cat):
        if time.monotonic() - t0 > budget:
            tried.append("TIMEOUT")
            break
        try:
            ms, S = search_border_scheme(sch, max_pairs)
        except OverflowError as e:
            tried.append((sch, f"skip {e}"))
            continue
        tried.append((sch, S, ms is not None))
        if ms:
            vals = check_border(sch, ms)
            return dict(order=n, family="bordered GS", scheme=[list(x) for x in sch], masks=ms,
                        nonzero_correlations=vals, tried=[str(t) for t in tried])
    return dict(order=n, family="bordered GS", result=None, tried=[str(t) for t in tried])

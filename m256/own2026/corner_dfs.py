"""Depth-first search for a t x t corner of a +-1 seed matrix H equal to a pattern P at non-free
entries, up to row/column permutations and signs. Grows rows and columns alternately."""
import numpy as np, sys, time
def find(H, P, free, rng, max_nodes=2_000_000, branch=6):
    H = H.astype(np.int8); n = len(H); t = len(P)
    P = P.astype(np.int8); fx = ~free
    nodes = [0]
    def colcands(R, rs, k):
        # columns c and sign s with s * rs_i * H[R_i, c] = P[i, k] for fixed i < len(R)
        idx = [i for i in range(len(R)) if fx[i, k]]
        if not idx: return [(int(c), 1) for c in rng.permutation(n)]
        V = (np.array(rs)[idx, None] * H[np.array(R)[idx]]).astype(np.int8)    # m x n
        tgt = P[idx, k][:, None]
        plus = np.flatnonzero(np.all(V == tgt, axis=0)); minus = np.flatnonzero(np.all(V == -tgt, axis=0))
        out = [(int(c), 1) for c in plus] + [(int(c), -1) for c in minus]
        rng.shuffle(out); return out
    def rowcands(C, cs, k):
        idx = [j for j in range(len(C)) if fx[k, j]]
        if not idx: return [(int(r), 1) for r in rng.permutation(n)]
        V = (H[:, np.array(C)[idx]] * np.array(cs)[idx][None, :]).astype(np.int8)  # n x m
        tgt = P[k, idx][None, :]
        plus = np.flatnonzero(np.all(V == tgt, axis=1)); minus = np.flatnonzero(np.all(V == -tgt, axis=1))
        out = [(int(r), 1) for r in plus] + [(int(r), -1) for r in minus]
        rng.shuffle(out); return out
    sol = None
    def rec(R, rs, C, cs):
        nonlocal sol
        nodes[0] += 1
        if nodes[0] > max_nodes: return True
        k = len(C)
        if k == t: sol = (list(R), list(rs), list(C), list(cs)); return True
        # add column k (consistent with rows 0..k-1), then row k
        for c, s in colcands(R, rs, k)[:branch]:
            if c in C: continue
            C.append(c); cs.append(s)
            for r, sr in rowcands(C, cs, k)[:branch]:
                if r in R: continue
                R.append(r); rs.append(sr)
                if rec(R, rs, C, cs): return True
                R.pop(); rs.pop()
            C.pop(); cs.pop()
        return False
    for start in range(200):
        nodes[0] = 0
        if rec([], [], [], []) and sol: break
    return sol
def apply(H, sol):
    R, rs, C, cs = sol; n = len(H); t = len(R)
    rest_r = [i for i in range(n) if i not in set(R)]; rest_c = [j for j in range(n) if j not in set(C)]
    X = H[np.r_[R, rest_r]][:, np.r_[C, rest_c]].astype(np.int8).copy()
    X[:t] *= np.array(rs, dtype=np.int8)[:, None]; X[:, :t] *= np.array(cs, dtype=np.int8)[None, :]
    return X

def find_c(H, P, free, seed=1, maxnodes=200000, timeout=3000):
    """C implementation (cpp/cornerdfs): returns (R, rs, C, cs) or None."""
    import subprocess, pathlib
    exe = pathlib.Path(__file__).resolve().parent / 'cpp' / 'cornerdfs'
    n = len(H); t = len(P); Pz = np.where(free, 0, P).astype(int)
    lines = [f'{n} {t} {seed} {maxnodes}'] + [''.join('+' if v > 0 else '-' for v in row) for row in H]
    lines += [' '.join(map(str, row)) for row in Pz]
    try:
        p = subprocess.run([str(exe)], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    out = p.stdout.split('\n')
    if not out or out[0] != 'OK': return None
    R, rs, C, cs = ([int(v) for v in out[i].split()] for i in range(1, 5))
    return R, rs, C, cs

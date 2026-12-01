"""Mod-256 bordered GS search for n = 4 + 4*178 = 716 over G = Z_2 x Z_89, with words constant
on orbits of a multiplier subgroup H <= Z_89^* (acting on the second coordinate).

Target (Lean L4Check.checkBord 716 2 89): four +-1 words on G (index x1*89+x2) with
  sum_i PAF_i(u) == -4 (mod 256) for all u != 0, and word sums == (2,0,0,0) (mod 256).
Exhaustive meet-in-the-middle over orbit assignments. No external data is read.
Usage: python3 bord_orbit.py k   (|H| = k, k | 88)
"""
import sys, itertools, json
import numpy as np

p = 89
k = int(sys.argv[1])
g = 3  # primitive root mod 89 (checked below)
assert len({pow(g, e, p) for e in range(p - 1)}) == p - 1
H = sorted({pow(g, (p - 1) // k * e, p) for e in range(k)})
m = (p - 1) // k
cosets = [sorted({(pow(g, j, p) * h) % p for h in H}) for j in range(m)]
# orbits on G: (e,{0}) and (e, coset j)
orbits = []
for e in range(2):
    orbits.append([(e, 0)])
    for c in cosets:
        orbits.append([(e, x) for x in c])
nv = len(orbits)  # 2 + 2m
reps = [o[0] for o in orbits if o[0] != (0, 0)]  # shift representatives
idx = lambda e, x: e * p + x
# basis: indicator vectors of orbits
B = np.zeros((nv, 2 * p), dtype=np.int64)
for j, o in enumerate(orbits):
    for (e, x) in o:
        B[j, idx(e, x)] = 1
# all words: sign vectors s in {+-1}^nv
S = np.array(list(itertools.product([1, -1], repeat=nv)), dtype=np.int64)
W = S @ B  # (2^nv, 178)
def shift_idx(u):
    e, x = u
    return np.array([idx((a + e) % 2, (b + x) % p) for a in range(2) for b in range(p)])
PAF = np.stack([(W * W[:, shift_idx(u)]).sum(1) for u in reps], 1)  # (N, R)
rs = W.sum(1)
print(f"k={k} m={m} vars/word={nv} words={len(W)} reps={len(reps)}", flush=True)
Z = np.where(rs == 0)[0]
T2 = np.where(np.abs(rs) == 2)[0]
print("rsum0:", len(Z), "rsum+-2:", len(T2), flush=True)
R = len(reps)
def key(v):  # v: (n,R) int -> hashable mod 256 bytes
    return [bytes(r) for r in (v % 256).astype(np.uint8)]
# left: (w0 in T2, w1 in Z); right: (w2, w3 in Z, w2<=w3)
# need PAF0+PAF1 == -4 - (PAF2+PAF3) mod 256
right = {}
Zp = PAF[Z]
for a in range(len(Z)):
    v = Zp[a][None, :] + Zp[a:]
    for b, kk in zip(range(a, len(Z)), key((-4 - v))):
        right.setdefault(kk, (Z[a], Z[b]))
print("right keys:", len(right), flush=True)
sols = []
for i0 in T2:
    v = PAF[i0][None, :] + Zp
    for b, kk in zip(range(len(Z)), key(v)):
        if kk in right:
            sols.append((int(i0), int(Z[b])) + tuple(int(x) for x in right[kk]))
            break
    if sols:
        break
print("solutions:", len(sols), flush=True)
if sols:
    ws = [W[i].copy() for i in sols[0]]
    if ws[0].sum() == -2:
        ws[0] = -ws[0]
    # direct check
    tot = np.zeros(2 * p, dtype=np.int64)
    for w in ws:
        for e in range(2):
            for x in range(p):
                tot[idx(e, x)] += (w * w[shift_idx((e, x))]).sum()
    assert tot[0] == 712 and all((tot[j] + 4) % 256 == 0 for j in range(1, 2 * p))
    assert [int(w.sum()) % 256 for w in ws] == [2, 0, 0, 0]
    words = ["".join('+' if c > 0 else '-' for c in w) for w in ws]
    json.dump(dict(n=716, t=2, s=89, k=k, H=H, words=words,
                   totals=sorted(set(int(x) for x in tot[1:]))), open(f"bord_k{k}.json", "w"), indent=1)
    print("WROTE", f"bord_k{k}.json", sorted(set(int(x) for x in tot[1:])))

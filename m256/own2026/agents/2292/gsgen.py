"""Generic exhaustive MITM for (bordered) GS mod 256 on G = Z_t x Z_s (index x1*s+x2), words
constant on orbits of a multiplier subgroup H <= (Z/lcm(t,s))^* acting diagonally.
mode 'gs'  : combined PAF == 0 (mod 256) at u != 0 (checkAbel n=4ts)
mode 'bord': combined PAF == -4 (mod 256), word sums == (2,0,0,0) mod 256 (checkBord n=4+4ts)
Usage: gsgen.py mode t s gens [maxpairs]
No external data read."""
import sys, json, math, itertools, numpy as np
mode, t, s = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
gens = [int(x) for x in sys.argv[4].split(',')]
maxn = int(sys.argv[5]) if len(sys.argv) > 5 else 6000
N = t * s; l = t * s // math.gcd(t, s)
H = {1}
while True:
    new = {h * g % l for h in H for g in gens} | H
    if new == H: break
    H = new
H = sorted(H)
el = [(a, b) for a in range(t) for b in range(s)]
idx = lambda a, b: (a % t) * s + (b % s)
cat = -np.ones(N, dtype=np.int64); c = 0
for (a, b) in el:
    if cat[idx(a, b)] < 0:
        for h in H: cat[idx(a * h, b * h)] = c
        c += 1
negH = sorted(set(H) | {(-h) % l for h in H})
cls = -np.ones(N, dtype=np.int64); reps = []
for (a, b) in el:
    i = idx(a, b)
    if i == 0 or cls[i] >= 0: continue
    for h in negH: cls[idx(a * h, b * h)] = len(reps)
    reps.append((a, b))
R = len(reps)
print(f'mode={mode} t={t} s={s} gens={gens} |H|={len(H)} -1inH={(l-1) in H} cats={c} classes={R}', flush=True)
if c > 24: print('too many cats'); sys.exit()
S = 1 - 2 * ((np.arange(1 << c)[:, None] >> np.arange(c)[None, :]) & 1)
W = S[:, cat].astype(np.int64)  # 2^c x N
sh = [np.array([idx(a + u1, b + u2) for (a, b) in el]) for (u1, u2) in reps]
PAF = np.stack([(W * W[:, ix]).sum(1) for ix in sh], 1)
rs = W.sum(1)
target = 0 if mode == 'gs' else -4
def uniq(sel):
    P = PAF[sel] % 256
    U, first = np.unique(P, axis=0, return_index=True)
    return U, sel[first]
if mode == 'gs':
    A, Ai = uniq(np.arange(len(W))); B, Bi = A, Ai; C, Ci = A, Ai
else:
    A, Ai = uniq(np.where((rs % 256 == 2) | (rs % 256 == 254))[0])
    B, Bi = uniq(np.where(rs % 256 == 0)[0]); C, Ci = B, Bi
print('distinct', len(A), len(B), flush=True)
if len(A) * len(B) > maxn ** 2 or len(B) ** 2 > maxn ** 2: print('too big'); sys.exit()
def keys(X): return [bytes(r) for r in (X % 256).astype(np.uint8)]
right = {}
for i in range(len(C)):
    v = target - (C[i][None, :] + C[i:])
    for j, k in zip(range(i, len(C)), keys(v)): right.setdefault(k, (i, j))
sol = None
for i in range(len(A)):
    v = A[i][None, :] + B
    for j, k in enumerate(keys(v)):
        if k in right: sol = (Ai[i], Bi[j], Ci[right[k][0]], Ci[right[k][1]]); break
    if sol: break
print('solution', sol is not None, flush=True)
if sol:
    ws = [W[i].copy() for i in sol]
    if mode == 'bord' and ws[0].sum() % 256 == 254: ws[0] = -ws[0]
    tot = np.zeros(N, dtype=np.int64)
    for (u1, u2) in el:
        ix = np.array([idx(a + u1, b + u2) for (a, b) in el])
        tot[idx(u1, u2)] = sum(int((w * w[ix]).sum()) for w in ws)
    ok = tot[0] == 4 * N and all((tot[1:] - target) % 256 == 0)
    if mode == 'bord': ok = ok and [int(w.sum()) % 256 for w in ws] == [2, 0, 0, 0]
    print('verified', ok, sorted(set(tot[1:].tolist())))
    n = 4 * N if mode == 'gs' else 4 + 4 * N
    json.dump(dict(n=n, mode=mode, t=t, s=s, gens=gens, H=H, ok=bool(ok), words=[''.join('+' if x > 0 else '-' for x in w) for w in ws],
                   totals=sorted(set(tot[1:].tolist()))), open(f'{mode}_{t}x{s}_{"_".join(map(str,gens))}.json', 'w'), indent=1)

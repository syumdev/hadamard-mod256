"""Own code: rank-4 GS patch search on G = F_27 x F_19 (additive), words constant on orbits of an odd-order
subgroup H of F_27^* x F_19^* (componentwise multiplication), all word sums == 1 (mod 256),
combined PAF == T (mod 256) at all nonzero shifts.  F_27 = F_3[z]/(z^3 - z + 1).  Exhaustive (four1).
Usage: python3 rank4f.py T   (loops over all odd-order subgroups)"""
import sys, json, subprocess, numpy as np, itertools as it
T = int(sys.argv[1]) % 256
def f27mul(a, b):
    A = [a % 3, a // 3 % 3, a // 9]; B = [b % 3, b // 3 % 3, b // 9]; c = [0] * 5
    for i in range(3):
        for j in range(3): c[i + j] += A[i] * B[j]
    for d in (4, 3):  # z^3 = z - 1
        v = c[d]; c[d] = 0; c[d - 2] += v; c[d - 3] -= v
    return sum((c[i] % 3) * 3 ** i for i in range(3))
def f27add(a, b): return sum(((a // 3 ** i % 3 + b // 3 ** i % 3) % 3) * 3 ** i for i in range(3))
n = 27 * 19
el = [(a, b) for a in range(27) for b in range(19)]; ix = {e: i for i, e in enumerate(el)}
ADD = np.array([[ix[(f27add(x[0], y[0]), (x[1] + y[1]) % 19)] for y in el] for x in el])
g27 = next(g for g in range(2, 27) if len({1} | {x for x in [1] for _ in []}) and len(set(it.accumulate([g] * 26, f27mul))) == 26)
g19 = 2
def mul(m, e): return ix[(f27mul(m[0], e[0]), m[1] * e[1] % 19)]
def gen(gs):
    H = {(1, 1)}; fr = [(1, 1)]
    while fr:
        x = fr.pop()
        for g in gs:
            y = (f27mul(x[0], g[0]), x[1] * g[1] % 19)
            if y not in H: H.add(y); fr.append(y)
    return H
p27 = lambda k: list(it.accumulate([g27] * k, f27mul))[-1] if k else 1
cands = set()
A13 = [p27(2 * j) for j in range(13)]; B9 = [pow(g19, 2 * j, 19) for j in range(9)]
for a in A13:
    for b in B9:
        for a2 in A13:
            for b2 in B9:
                cands.add(frozenset(gen([(a, b), (a2, b2)])))
neg = (p27(13), 18)
seenH = []
for H in sorted(cands, key=len, reverse=True):
    Hn = H | {(f27mul(h[0], neg[0]), h[1] * neg[1] % 19) for h in H}
    cat = -np.ones(n, dtype=np.int64); c = 0
    for i, e in enumerate(el):
        if cat[i] < 0:
            for h in H: cat[mul(h, e)] = c
            c += 1
    reps = []; seen = set()
    for i, e in enumerate(el):
        if i == ix[(0, 0)] or i in seen: continue
        o = {mul(h, e) for h in Hn}; seen |= o; reps.append(i)
    if c > 22: continue
    N = np.zeros((len(reps), c, c), dtype=np.int64)
    for r_, u in enumerate(reps): np.add.at(N[r_], (cat, cat[ADD[np.arange(n), u]]), 1)
    sz = np.bincount(cat, minlength=c)
    d = {}
    for s0 in range(0, 1 << c, 1 << 16):
        m = np.arange(s0, min(1 << c, s0 + (1 << 16)), dtype=np.int64)
        V = 1 - 2 * ((m[:, None] >> np.arange(c)[None, :]) & 1)
        sel = np.where((V @ sz) % 256 == 1)[0]
        if not len(sel): continue
        P = np.einsum('mi,rij,mj->mr', V[sel], N, V[sel])
        for j, row in zip(m[sel], P): d.setdefault(tuple(int(v) for v in row), int(j))
    vecs = list(d); print(f'|H|={len(H)} orbits={c} classes={len(reps)} vecs={len(vecs)}', end=' ', flush=True)
    if not vecs: print(); continue
    A = np.array(vecs, dtype=np.int32); fn = 'four_f27x19_2284.bin'
    with open(fn, 'wb') as f: np.array([len(vecs), A.shape[1], T], dtype=np.int32).tofile(f); A.tofile(f)
    out = subprocess.run(['./four1', fn, '1'], capture_output=True, text=True)
    print(out.stderr.strip(), flush=True)
    if out.stdout.strip():
        q = [int(x) for x in out.stdout.split()[:4]]; ms = [d[vecs[i]] for i in q]
        ws = [1 - 2 * ((mm >> cat) & 1) for mm in ms]
        tot = np.zeros(n, dtype=np.int64)
        for w in ws: tot += np.array([int(w @ w[ADD[np.arange(n), u]]) for u in range(n)])
        assert tot[ix[(0,0)]] == 4 * n and all((tot[u] - T) % 256 == 0 for u in range(n) if u != ix[(0,0)])
        rec = dict(group='F27xF19', T=T, H=sorted(H), masks=ms, cat=cat.tolist(), sums=[int(w.sum()) for w in ws],
                   words=[''.join('+' if v > 0 else '-' for v in w) for w in ws])
        json.dump(rec, open(f'rank4f_T{T}_H{len(H)}.json', 'w')); print('FOUND', rec['sums']); break

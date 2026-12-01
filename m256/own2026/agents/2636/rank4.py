"""Own code: rank-4 GS patch search (Prop. rank-2/4, Lean rank4_step) on Z_n, words constant on the
orbits of a multiplier subgroup H (generators given), all word sums == r (mod 256), r in {1,129},
combined PAF == T (mod 256) at every nonzero shift.  Exhaustive via four1 (C) over distinct PAF vectors.
Usage: python3 rank4.py n gens T [r]"""
import sys, json, math, subprocess, numpy as np, itertools as it
n = int(sys.argv[1]); gens = [int(x) for x in sys.argv[2].split(',')]; T = int(sys.argv[3]) % 256
rr = int(sys.argv[4]) if len(sys.argv) > 4 else None
def gen(gs):
    H = {1}; fr = [1]
    while fr:
        x = fr.pop()
        for g in gs:
            y = x * g % n
            if y not in H: H.add(y); fr.append(y)
    return sorted(H)
H = gen(gens); Hn = gen(gens + [n - 1])
cat = -np.ones(n, dtype=np.int64); orbs = []
for x in range(n):
    if cat[x] < 0:
        o = sorted({x * h % n for h in H}); cat[o] = len(orbs); orbs.append(o)
c = len(orbs); reps = []; seen = set()
for x in range(1, n):
    if x not in seen: seen |= {x * h % n for h in Hn}; reps.append(x)
xs = np.arange(n); N = np.zeros((len(reps), c, c), dtype=np.int64)
for r_, u in enumerate(reps): np.add.at(N[r_], (cat, cat[(xs + u) % n]), 1)
sz = np.bincount(cat, minlength=c)
print(f'n={n} |H|={len(H)} -1inH={(n-1) in H} orbits={c} classes={len(reps)} T={T}', flush=True)
res = {}
for s0 in range(0, 1 << c, 1 << 16):
    m = np.arange(s0, min(1 << c, s0 + (1 << 16)), dtype=np.int64)
    V = 1 - 2 * ((m[:, None] >> np.arange(c)[None, :]) & 1)
    rs = V @ sz
    for want in ((1, 129) if rr is None else (rr,)):
        sel = np.where(rs % 256 == want)[0]
        if not len(sel): continue
        P = np.einsum('mi,rij,mj->mr', V[sel], N, V[sel])
        d = res.setdefault(want, {})
        for j, row in zip(m[sel], P): d.setdefault(tuple(int(v) for v in row), int(j))
found = None
for want, d in res.items():
    vecs = list(d.keys()); print('r', want, 'distinct PAF vectors', len(vecs), flush=True)
    A = np.array(vecs, dtype=np.int32)
    fn = f'four_{n}_{len(H)}_{want}.bin'
    with open(fn, 'wb') as f:
        np.array([len(vecs), A.shape[1], T], dtype=np.int32).tofile(f); A.tofile(f)
    out = subprocess.run(['./four1', fn, '3'], capture_output=True, text=True)
    print(out.stderr.strip(), flush=True)
    lines = out.stdout.split()
    if lines:
        q = [int(x) for x in out.stdout.split('\n')[0].split()]
        found = (want, [d[vecs[i]] for i in q]); break
if found:
    want, ms = found
    ws = [1 - 2 * ((mm >> cat) & 1) for mm in ms]
    tot = np.zeros(n, dtype=np.int64)
    for w in ws:
        for u in range(n): tot[u] += int(w @ np.roll(w, -u))
    assert tot[0] == 4 * n and np.all((tot[1:] - T) % 256 == 0) and all(int(w.sum()) % 256 == want for w in ws)
    rec = dict(n=n, H=H, gens=gens, T=T, r=want, masks=ms, sums=[int(w.sum()) for w in ws],
               totals=sorted(set(int(x) for x in tot[1:])), words=[''.join('+' if v > 0 else '-' for v in w) for w in ws])
    fn = f'rank4_{n}_H{len(H)}_T{T}.json'; json.dump(rec, open(fn, 'w'), indent=1); print('FOUND', fn, rec['sums'], rec['totals'])
else: print('none')

"""Drive cpp/wordscan on an orbit scheme; validate every reported record in Python; write scan.jsonl."""
import json, sys, subprocess, numpy as np, itertools as it
from fields import Group, OrbitGroup
def scheme_input(G, Atabs):
    N, sz, reps = G.structure(); k = G.k; z = int(G.lab[0])
    nz = [c for c in range(k) if c != z]
    lines = [f'{k} {len(nz)}', ' '.join(map(str, sz)), str(z), ' '.join(map(str, nz)), ' '.join(map(str, N.ravel()))]
    for h in (2, 4, 8, 16):
        A = Atabs.get(h, [])
        lines.append(str(len(A)))
        for base, vec in A: lines.append(f'{base} ' + ' '.join(map(str, vec)))
    return '\n'.join(lines) + '\n', N, sz, nz, reps
def sym_words(G, N, sz, nz, reps, maxw=4096):
    k = G.k; negcls = np.zeros(k, dtype=np.int64)
    for c, u in reps.items(): negcls[c] = G.lab[G.negate(np.array([u]))[0]]
    # symmetric masks: constant on {c, negcls[c]}
    pairs = sorted({tuple(sorted((c, int(negcls[c])))) for c in range(k)})
    if len(pairs) > 12: pairs_use = None
    out = []
    for bits in range(1 << len(pairs)):
        if len(out) >= maxw: break
        v = np.ones(k, dtype=np.int64)
        for i, pr in enumerate(pairs):
            if bits >> i & 1:
                for c in set(pr): v[c] = -1
        P = np.einsum('kcd,c,d->k', N, v, v)[nz] % 256; r = int(v @ sz) % 256
        mask = int(sum(1 << c for c in range(k) if v[c] < 0))
        out.append((mask, P, r))
    return out
def build_A(syms):
    A = {}
    for h in (2, 4, 8, 16):
        lst = []; meta = []
        for rr in (1, 129):
            S = [x for x in syms if x[2] == rr]
            seen = set()
            for (mv, Pv, _), (mz, Pz, _) in it.product(S, S):
                vec = ((h - 1) * Pv + Pz) % 256
                d = tuple(((vec - vec[0]) % 256).tolist())
                if d in seen: continue
                seen.add(d); lst.append((int(vec[0]), list(d))); meta.append((mv, mz, rr))
        A[h] = (lst, meta)
    return A
if __name__ == '__main__':
    spec = json.loads(sys.argv[1]); tag = sys.argv[2]
    G = OrbitGroup(spec['qs'], spec['gens']) if 'gens' in spec else Group(spec['qs'], spec['es'])
    N, sz, reps = G.structure(); nz = [c for c in range(G.k) if c != int(G.lab[0])]
    syms = sym_words(G, N, sz, nz, reps)
    A = build_A(syms)
    inp, N, sz, nz, reps = scheme_input(G, {h: v[0] for h, v in A.items()})
    p = subprocess.run(['./cpp/wordscan'], input=inp, capture_output=True, text=True)
    res = {}
    for line in p.stdout.splitlines():
        f = line.split()
        if f[0] == 'C':
            j, c, r, m = map(int, f[1:])
            if r not in (1, 129): continue
            # dyadic with trivial V,Z (J: P=p, 2delta-J: P=p-4): h P_W + (h-1)P_V + P_Z
            for h in (2, 4, 8, 16):
                if 256 // h > (1 << j): continue
                for (pv, pz, rv) in [(G.p, G.p, G.p % 256), (G.p, G.p - 4, G.p % 256), (G.p - 4, G.p, G.p % 256), (G.p - 4, G.p - 4, G.p % 256)]:
                    cc = (h * c + (h - 1) * pv + pz) % 256; s = (2 * h - cc) % 256
                    if s % 8 == 4: res.setdefault(f'dy{h}t', {}).setdefault(str(s), [m, pv, pz, r])
        elif f[0] == 'G2':
            r, c, m1, m2 = map(int, f[1:]); s = (2 - c) % 256
            if s % 8 == 4: res.setdefault('gs2', {}).setdefault(str(s), [m1, m2, r])
        elif f[0] == 'D':
            h, c, m, ai = map(int, f[1:]); s = (2 * h - c) % 256
            if s % 8 == 4: res.setdefault(f'dy{h}', {}).setdefault(str(s), [m, *A[h][1][ai]])
    rec = dict(spec=spec, p=G.p, k=G.k, res=res, err=p.stderr[-300:])
    open('scan.jsonl', 'a').write(json.dumps(rec) + '\n')
    triv = {4, 12, 20, 28, 36, 60, 68, 124}
    print(tag, spec, G.k, {f: sorted(int(x) for x in v if int(x) not in triv) for f, v in res.items() if any(int(x) not in triv for x in v)}, flush=True)

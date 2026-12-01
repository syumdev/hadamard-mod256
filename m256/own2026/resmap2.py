"""Residue map over products of finite fields with cyclotomic class words.
Families (Round 6): gs2 (t=2), gs4 (t=4) GS-of-circulants with common sum residue r in {1,129};
dyadic h=2,4,8,16 (t=2h): h*P_W + (h-1)*P_V + P_Z, V,Z symmetric with equal sum residue.
Condition: weighted combined PAF == t - s (mod 256) at all nonzero shifts. Output resmap2.jsonl."""
import json, sys, numpy as np, itertools as it, time, sympy as sp
from fields import Group
MAXK = int(sys.argv[2]) if len(sys.argv) > 2 else 20
specs = [tuple(int(y) for y in x.split('x')) for x in sys.argv[1].split(',')]
out = open('resmap2.jsonl', 'a')
def index_choices(qs, maxk):
    opts = [[e for e in sp.divisors(q - 1)] for q in qs]
    for es in it.product(*opts):
        if int(np.prod([e + 1 for e in es])) <= maxk: yield es
for qs in specs:
    p = int(np.prod(qs))
    for es in index_choices(qs, MAXK):
        G = Group(qs, es); N, sz, reps = G.structure(); k = G.k
        if any(s == 0 for s in sz): continue
        m = np.arange(1 << k); V = 1 - 2 * ((m[:, None] >> np.arange(k)) & 1)
        P = np.einsum('kcd,wc,wd->wk', N, V, V, optimize=True)
        nz = [c for c in range(k) if c != int(G.lab[0])]
        P = P[:, nz] % 256; r = (V @ sz) % 256
        # symmetric words: class of -x for each class representative
        negcls = np.zeros(k, dtype=np.int64)
        for c, u in reps.items(): negcls[c] = G.lab[G.negate(np.array([u]))[0]]
        sym = np.all(V == V[:, negcls], axis=1)
        res = {}
        def note(fam, s, info):
            if s % 8 == 4: res.setdefault(fam, {}).setdefault(str(s), info)
        def diffkey(X): return ((X - X[:, :1]) % 256)
        for rr in (1, 129):
            iw = np.where(r == rr)[0]
            if not len(iw): continue
            Pw = P[iw]
            # gs2: P_a + P_b == c
            D = diffkey(Pw); tab = {}
            for j in range(len(iw)): tab.setdefault(D[j].tobytes(), []).append(j)
            for j in range(len(iw)):
                for q in tab.get(((-D[j]) % 256).tobytes(), [])[:4]:
                    c = (int(Pw[j, 0]) + int(Pw[q, 0])) % 256; note('gs2', (2 - c) % 256, [int(m[iw[j]]), int(m[iw[q]]), rr])
            # gs4 via pair sums
            if len(iw) <= 3000:
                I, J = np.triu_indices(len(iw)); S = (Pw[I] + Pw[J]) % 256; DS = diffkey(S); tab2 = {}
                for q in range(len(I)): tab2.setdefault(DS[q].tobytes(), {}).setdefault(int(S[q, 0]), q)
                seen = set()
                for q in range(len(I)):
                    key = ((-DS[q]) % 256).tobytes()
                    if key in seen: continue
                    d = tab2.get(key)
                    if d:
                        seen.add(key)
                        for s0, z in d.items():
                            c = (int(S[q, 0]) + s0) % 256
                            note('gs4', (4 - c) % 256, [int(m[iw[I[q]]]), int(m[iw[J[q]]]), int(m[iw[I[z]]]), int(m[iw[J[z]]]), rr])
        # dyadic
        iS_all = np.where(sym)[0]
        for h in (2, 4, 8, 16):
            t = 2 * h
            for rr in (1, 129):
                iS = iS_all[r[iS_all] == rr]
                if len(iS) > 1500: iS = iS[:1500]
                if not len(iS): continue
                A = ((h - 1) * P[iS][:, None, :] + P[iS][None, :, :]).reshape(-1, len(nz)) % 256
                DA = {}
                for j in range(len(A)): DA.setdefault(((A[j] - A[j][0]) % 256).tobytes(), {}).setdefault(int(A[j][0]), j)
                iw = np.where(np.isin(r, [1, 129]))[0]; B = (h * P[iw]) % 256
                for j in range(len(iw)):
                    d = DA.get(((-(B[j] - B[j][0])) % 256).tobytes())
                    if d:
                        for a0, ja in d.items():
                            c = (int(B[j][0]) + a0) % 256
                            note(f'dy{h}', (t - c) % 256, [int(m[iw[j]]), int(m[iS[ja // len(iS)]]), int(m[iS[ja % len(iS)]]), rr])
        rec = dict(qs=qs, es=list(es), p=p, k=k, res=res)
        out.write(json.dumps(rec) + '\n'); out.flush()
        print(qs, es, k, {f: sorted(int(x) for x in v) for f, v in res.items()}, flush=True)

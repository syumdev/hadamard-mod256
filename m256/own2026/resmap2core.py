import numpy as np, itertools as it
def analyse(G):
    N, sz, reps = G.structure(); k = G.k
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

    return res

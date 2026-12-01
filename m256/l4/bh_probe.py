import sys, numpy as np
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
def classify(X):
    m=len(X); i=np.arange(m)
    if not X.any(): return 'Z'
    if np.array_equal(X, X[0][(i[None,:]-i[:,None])%m]): return 'C'
    if np.array_equal(X, X[0][(i[None,:]+i[:,None])%m]): return 'B'
    return '.'
for n,w in [(5588,127),(6580,35),(3052,109)]:
    H=dense_from_png(n).astype(np.int64); g=n//w
    kinds={}
    pats={}
    for p in range(g):
        for q in range(g):
            X=H[p*w:(p+1)*w, q*w:(q+1)*w]; k=classify(X); kinds[k]=kinds.get(k,0)+1
            if k in 'CB':
                r=X[0] if k=='C' else X[0]
                key=tuple(r) if r[0]>0 else tuple(-r)
                pats.setdefault((k,key),0); pats[(k,key)]+=1
    print(n,w,g,kinds,'distinct patterns',len(pats))

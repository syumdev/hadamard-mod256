import sys, numpy as np
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
from signcirc import test
def kind(X):
    m=len(X); i=np.arange(m)
    if np.array_equal(X, X[0][(i[None,:]-i[:,None])%m]): return 'C'
    if np.array_equal(X, X[0][(i[None,:]+i[:,None])%m]): return 'B'
    return test(X)
for n,k in [(668,1),(716,1),(1388,5),(1916,3)]:
    H=dense_from_png(n).astype(np.int64); m=(n-4*k)//4
    for off in [4*k, 0]:
        S=H[off:off+4*m, off:off+4*m] if off else H[n-4*m:, n-4*m:]
        print(n,k,'off',off, [[kind(S[p*m:(p+1)*m, q*m:(q+1)*m]) for q in range(4)] for p in range(4)])

import sys, numpy as np
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
def rank1(P):
    return np.array_equal(P*P[0,0], np.outer(P[:,0],P[0,:]))
def test(X):
    m=len(X)
    i=np.arange(m)
    X1=X[(i+1)%m][:,(i+1)%m]
    P=X*X1
    r=rank1(P)
    Y=X.copy()
    # back-circulant check: X[i,j]X[i+1,j-1]
    X2=X[(i+1)%m][:,(i-1)%m]
    r2=rank1(X*X2)
    return ('signC' if r else '')+('signB' if r2 else '') or '.'
for n in map(int, sys.argv[1:]):
    H=dense_from_png(n).astype(np.int64); m=n//4
    print(n, [[test(H[p*m:(p+1)*m, q*m:(q+1)*m]) for q in range(4)] for p in range(4)])

import sys, numpy as np
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
def kind(X):
    m=len(X)
    # circulant: X[i,j]=f(j-i)
    i=np.arange(m)
    f=X[0]
    circ=np.array_equal(X, f[(i[None,:]-i[:,None])%m])
    # back-circulant: X[i,j]=g(i+j)
    g=X[0]
    back=np.array_equal(X, g[(i[None,:]+i[:,None])%m])
    return 'C' if circ else ('B' if back else '.')
for n in map(int, sys.argv[1:]):
    H=dense_from_png(n).astype(np.int64)
    m=n//4
    print(n, m, [[kind(H[p*m:(p+1)*m, q*m:(q+1)*m]) for q in range(4)] for p in range(4)])

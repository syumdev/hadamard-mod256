import sys, numpy as np
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
def kind(X):
    m=len(X); i=np.arange(m)
    if np.array_equal(X, X[0][(i[None,:]-i[:,None])%m]): return 'C'
    if np.array_equal(X, X[0][(i[None,:]+i[:,None])%m]): return 'B'
    # circulant up to row/col sign: normalize by first row & column signs
    return '.'
for n in map(int, sys.argv[1:]):
    H=dense_from_png(n).astype(np.int64); m=n//4
    Hi=H.reshape(m,4,m,4).transpose(1,0,3,2).reshape(n,n)  # interleaved -> blocked
    print(n,'interleaved', [[kind(Hi[p*m:(p+1)*m, q*m:(q+1)*m]) for q in range(4)] for p in range(4)])
    # row sums and first rows
    print(' row0 sum',H[0].sum(),' col0 sum',H[:,0].sum(), 'H[0,:8]',H[0,:8], 'H[:8,0]',H[:8,0])

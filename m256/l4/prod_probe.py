import sys, numpy as np
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
def dev(word,a,b,sign):
    m=a*b; i=np.arange(m); i1,i2=i//b,i%b
    d1=(sign*i1[None,:]-i1[:,None])%a if sign==1 else (i1[None,:]+i1[:,None])%a
    d2=(sign*i2[None,:]-i2[:,None])%b if sign==1 else (i2[None,:]+i2[:,None])%b
    return word[d1*b+d2]
def kinds(X):
    m=len(X); out=[]
    for a in [d for d in range(1,m+1) if m%d==0]:
        b=m//a
        if np.array_equal(X,dev(X[0],a,b,1)): out.append(f'C{a}x{b}')
        # back: X[i,j] = g(i+j) : g = X[0]
        if np.array_equal(X,dev(X[0],a,b,-1)): out.append(f'B{a}x{b}')
    return out
if __name__=='__main__':
    for n,k in [(1388,5),(1916,3),(2148,3),(2636,3)]:
        H=dense_from_png(n).astype(np.int64); m=(n-4*k)//4; S=H[4*k:,4*k:]
        print(n,k,m,[kinds(S[:m, q*m:(q+1)*m]) for q in range(4)], kinds(S[m:2*m,m:2*m]))

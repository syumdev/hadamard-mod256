"""4-list meet-in-the-middle over DISTINCT orbit-word PAF vectors (mod 256) on Z_L.
Find a,b,c,d with P[a]+P[b]+P[c]+P[d] == T (mod 256) on all classes. Split on 3 classes.
Usage: mitm4.py npzfile target iters seed [split classes comma]"""
import sys, numpy as np, time
d=np.load(sys.argv[1]); U=d['U'].astype(np.int64); T=int(sys.argv[2]); iters=int(sys.argv[3]); rng=np.random.default_rng(int(sys.argv[4]))
R=U.shape[1]; K=[int(x) for x in sys.argv[5].split(',')] if len(sys.argv)>5 else [0,1,2]
rest=[j for j in range(R) if j not in K]
def enc(X): return ((X[:,0]%256)<<16)|((X[:,1]%256)<<8)|(X[:,2]%256)
kU=enc(U[:,K]); o=np.argsort(kU); ks=kU[o]
def pairs(v):
    need=enc((v[None,:]-U[:,K])%256)
    lo=np.searchsorted(ks,need,'left'); hi=np.searchsorted(ks,need,'right'); cnt=hi-lo
    tot=int(cnt.sum()); A=np.repeat(np.arange(len(U)),cnt)
    B=o[np.repeat(lo,cnt)+(np.arange(tot)-np.repeat(np.cumsum(cnt)-cnt,cnt))]
    return A,B
W=np.array([1<<(8*i) for i in range(len(rest))],dtype=np.uint64)
def h(X): 
    X=(X%256).astype(np.uint64); return (X*W[None,:]).sum(1)  # wraps in uint64; 8 classes fit exactly
t0=time.time()
for it in range(iters):
    a0,b0=rng.integers(0,len(U),2); v=(U[a0,K]+U[b0,K])%256
    A,B=pairs(v); C,D=pairs((T-v)%256)
    h1=h(U[A][:,rest]+U[B][:,rest]); h2=h(T-U[C][:,rest]-U[D][:,rest])
    com,i1,i2=np.intersect1d(h1,h2,return_indices=True)
    print(f'it={it} pairs={len(A)},{len(C)} hits={len(com)} {time.time()-t0:.0f}s',flush=True)
    for x,y in zip(i1,i2):
        q=[int(A[x]),int(B[x]),int(C[y]),int(D[y])]
        if np.all((U[q].sum(0)-T)%256==0):
            print('SOL',q,flush=True); np.save(sys.argv[1]+'.sol.npy',np.array(q)); sys.exit(0)
print('none')

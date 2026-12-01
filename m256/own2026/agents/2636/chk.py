import numpy as np
d=np.load('paf_q659_e14.npz');P=d['P'];r=d['r']
idx=np.arange(len(P));idx=idx[(idx&1)==0]
def cl(v): return idx[np.abs(r[idx])==v]
A,B,C,D=cl(1),cl(93),cl(95),cl(95)
Pm=P%256
for k in range(1,8):
    W=np.array([256**j for j in range(k)],dtype=np.int64)
    I,J=np.meshgrid(A,B,indexing='ij');k1=((Pm[I.ravel(),:k]+Pm[J.ravel(),:k])%256)@W
    K,L=np.meshgrid(C,D,indexing='ij');k2=((-(Pm[K.ravel(),:k]+Pm[L.ravel(),:k]))%256)@W
    u1,c1=np.unique(k1,return_counts=True);u2,c2=np.unique(k2,return_counts=True)
    com,i1,i2=np.intersect1d(u1,u2,return_indices=True)
    print(k,(c1[i1].astype(float)*c2[i2]).sum(), len(k1)*len(k2)/64.**k)

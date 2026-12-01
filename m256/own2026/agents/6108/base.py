import numpy as np, itertools as it
H=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]],dtype=np.int64)
def T(B,Hi=H,Hk=H):  # B_ki from B_ik
    return (Hk@B.T@Hi)//4
def allB():
    rows=np.array(list(it.product([-1,0,1],repeat=4)),dtype=np.int64)
    out=[]
    L=np.zeros((16,16),dtype=np.int64)
    for k in range(16):
        B=np.zeros(16,dtype=np.int64);B[k]=1;B=B.reshape(4,4); L[:,k]=(H@B.T@H).ravel()
    R8=np.array(list(it.product([-1,0,1],repeat=8)),dtype=np.int64)
    A=R8@L[:,:8].T
    for b in R8:
        tot=A+b@L[:,8:].T
        ok=np.all((tot%4==0)&(np.abs(tot)<=4),axis=1)
        for i in np.flatnonzero(ok):
            out.append(np.r_[R8[i],b])
    return np.array(out)

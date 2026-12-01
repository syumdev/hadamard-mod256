# Block search for M given N = I4 (x) H4 (t=16, x=4, y=11): M = [A_i on diag, 2B_ij off], B_ki = H B_ik^T H /4.
import numpy as np, itertools as it, sys, time, json
from collections import defaultdict
from base import H
d=np.load('sets.npz'); full,perm,A=d['full'],d['perm'],d['A']
T=lambda B:(H@B.T@H)//4
SP=[]
for p in it.permutations(range(4)):
    for s in it.product([1,-1],repeat=4):
        P=np.zeros((4,4),dtype=np.int64)
        for i in range(4): P[i,p[i]]=s[i]
        SP.append(P)
aut=[(P,Q) for P in SP for Q in SP if np.array_equal(P@H@Q.T,H)]
Ps=[P for P,Q in aut]; Qs=[Q for P,Q in aut]
def reps(S, act):
    seen=set(); out=[]
    for B in S:
        if B.tobytes() in seen: continue
        out.append(B)
        for X in act(B): seen.add(X.tobytes())
    return out
perm_reps=reps(perm, lambda B:[P@B@Q.T for P in Ps for Q in Qs])
full_creps=reps(full, lambda B:[B@Q.T for Q in Qs])
print('perm reps',len(perm_reps),'full col-reps',len(full_creps),flush=True)
I4=np.eye(4,dtype=np.int64)
G=lambda X: X@X.transpose(*range(X.ndim-2),X.ndim-1,X.ndim-2)
gfull=G(full); gperm=G(perm); gA=G(A)
fullT=np.array([T(B) for B in full]); permT=np.array([T(B) for B in perm])
sols=[]; t0=time.time(); stats=defaultdict(int)
def level3(A1,A2,B12,B13,B14,B23,B24):
    B21,B31,B32,B41,B42=T(B12),T(B13),T(B23),T(B14),T(B24)
    g3=G(B31)+G(B32)  # + G(B34) + G(A3)/4 = 12I
    # diag3 over (B34 in perm, A3)
    for a3 in range(len(A)):
        A3=A[a3]
        need=12*I4*4-4*g3-gA[a3]   # = 4 G(B34)
        m=np.all(4*gperm==need,axis=(1,2))
        if not m.any(): continue
        idx=np.flatnonzero(m)
        B34=perm[idx]
        # (1,3): A1 B31^T + B13 A3^T + 2(B12 B32^T + B14 B34^T)=0
        r13=A1@B31.T+B13@A3.T+2*B12@B32.T
        ok=np.all(r13[None]+2*np.einsum('ab,ncb->nac',B14,B34)==0,axis=(1,2))
        # (2,3): A2 B32^T + B23 A3^T + 2(B21 B31^T + B24 B34^T)=0
        r23=A2@B32.T+B23@A3.T+2*B21@B31.T
        ok&=np.all(r23[None]+2*np.einsum('ab,ncb->nac',B24,B34)==0,axis=(1,2))
        stats['l3']+=int(ok.sum())
        for k in np.flatnonzero(ok):
            B34k=B34[k]; B43=T(B34k)
            g4=G(B41)+G(B42)+G(B43)
            need4=48*I4-4*g4
            for a4 in np.flatnonzero(np.all(gA==need4,axis=(1,2))):
                A4=A[a4]
                # (1,4): A1 B41^T + B14 A4^T + 2(B12 B42^T + B13 B43^T)
                if np.any(A1@B41.T+B14@A4.T+2*(B12@B42.T+B13@B43.T)): continue
                if np.any(A2@B42.T+B24@A4.T+2*(B21@B41.T+B23@B43.T)): continue
                if np.any(A3@B43.T+B34k@A4.T+2*(B31@B41.T+B32@B42.T)): continue
                return (A1,A2,A3,A4,B12,B13,B14,B23,B24,B34k)
    return None
def assemble(A1,A2,A3,A4,B12,B13,B14,B23,B24,B34):
    Bl=[[A1,2*B12,2*B13,2*B14],[2*T(B12),A2,2*B23,2*B24],[2*T(B13),2*T(B23),A3,2*B34],[2*T(B14),2*T(B24),2*T(B34),A4]]
    return np.block(Bl)
for B12 in perm_reps:
  B21=T(B12); gB21=G(B21)
  for B13 in full_creps:
    for B14 in full_creps:
      for a1 in range(len(A)):
        A1=A[a1]
        if np.any(4*(G(B12)+G(B13)+G(B14))+gA[a1]-48*I4): continue
        stats['l1']+=1
        # level 2 join: B23 (full), (B24 full, A2)
        # diag2: G(B21)+G(B23)+G(B24)+G(A2)/4=12I ; (1,2): A1 B21^T + B12 A2^T + 2(B13 B23^T + B14 B24^T) = 0
        left=defaultdict(list)
        X=2*np.einsum('ab,ncb->nac',B13,full)
        for i in range(len(full)): left[(X[i].tobytes(),gfull[i].tobytes())].append(i)
        c0=A1@B21.T
        for a2 in range(len(A)):
            A2=A[a2]
            rest=48*I4-4*gB21-gA[a2]  # = 4(g23+g24)
            Y=-(c0+B12@A2.T)[None]-2*np.einsum('ab,ncb->nac',B14,full)
            g23=(rest[None]-4*gfull)
            for j in range(len(full)):
                if np.any(g23[j]%4): continue
                key=(Y[j].tobytes(),(g23[j]//4).tobytes())
                for i in left.get(key,()):
                    stats['l2']+=1
                    r=level3(A1,A2,B12,B13,full[i],full[i]*0+B14 if False else B14,full[i],full[j]) if False else level3(A1,A2,B12,B13,B14,full[i],full[j])
                    if r is not None:
                        Mm=assemble(*r); N=np.kron(I4,H)
                        print('FOUND',flush=True)
                        assert np.array_equal(Mm@Mm.T,48*np.eye(16,dtype=np.int64)) and np.array_equal(Mm@N.T,N@Mm.T)
                        json.dump(dict(M=Mm.tolist(),N=N.tolist()),open('amicable_t16_x4_y11.json','w'))
                        print(Mm); sys.exit(0)
        print(dict(stats), round(time.time()-t0), flush=True)
print('DONE no solution', dict(stats))

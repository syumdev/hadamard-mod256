import numpy as np,itertools as it,pathlib,json
P=pathlib.Path(__file__).parent
I=np.eye(2,dtype=int);X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);Y=np.array([[0,-1j],[1j,0]]);H=np.array([[1,1],[1,-1]]);H4=np.kron(H,H);I4=np.eye(4,dtype=int)
A=np.array([-np.kron(X,I),-np.kron(Z,X)]);B=np.array([-np.kron(Y,I),-np.kron(Z,Y)]);Z4=np.kron(Z,Z)
# diagonal complex phase chosen so seed-compatible d=i at 0, constant elsewhere real signs Z
M0=np.kron(A[0]+A[1],H4)+np.kron(1j*I4-Z4,I4);N=np.kron(B[0]+B[1],H4)
print('M0,N',np.unique(M0@M0.conj().T),np.unique(N@N.conj().T),np.max(abs(M0@N.conj().T+N@M0.conj().T)),flush=True)
mask=(M0!=0)|(N!=0);m0=M0;nc=N.conj().T;mc=M0.conj().T
# exact signed permutation tensor candidates
monos=[]
for perm in it.permutations(range(4)):
 for s in it.product([1,-1],repeat=3):
  T=np.zeros((4,4),int);T[np.arange(4),perm]=[1,*s];monos.append(T)
found=[]
for a in monos:
 # each nonzero base entry must be either diag or both-bit flip
 ii,jj=np.nonzero(a)
 if np.any(~np.isin(ii^jj,[0,3])):continue
 for b in monos:
  T=np.kron(a,b)
  if np.any((T!=0)&mask):continue
  for z in [2,1+1j,1-1j]:
   F=z*T;Ft=F.conj().T
   if np.any(F@nc+N@Ft) or np.any(F@mc+M0@Ft):continue
   print('candidate',z,'base',a.tolist(),'tensor',b.tolist(),flush=True)
   if z==2:
    json.dump(dict(Freal=F.real.astype(int).tolist(),Fimag=F.imag.astype(int).tolist()),open(P/'coeff_found.json','w'));raise SystemExit
   for G in found:
    if not np.any((F!=0)&(G!=0)) and not np.any(F@G.conj().T+G@Ft):
     K=F+G;json.dump(dict(Freal=K.real.astype(int).tolist(),Fimag=K.imag.astype(int).tolist()),open(P/'coeff_found.json','w'));print('FOUND pair',flush=True);raise SystemExit
   found.append(F)
print('finished',len(found),flush=True)

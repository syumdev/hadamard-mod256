"""Standalone exact complex inflation witnesses. No external seed matrices."""
import numpy as np, sympy as sp, json, pathlib, sys
P=pathlib.Path(__file__).parent; p=65;t=16;M=128

def need(b,msg):
 if not bool(b):raise ValueError(msg)

def mul(A,B):
 ar,ai=A;br,bi=B
 return ar@br-ai@bi, ar@bi+ai@br

def adj(A):return A[0].T,-A[1].T

def gram(A):return mul(A,adj(A))

def coeff():
 I=np.eye(2,dtype=np.int64);X=np.array([[0,1],[1,0]],dtype=np.int64);Z=np.diag([1,-1]);J=np.array([[0,1],[-1,0]],dtype=np.int64);H=np.array([[1,1],[1,-1]],dtype=np.int64);H4=np.kron(H,H);I4=np.eye(4,dtype=np.int64)
 A=np.kron(-np.kron(X,I)-np.kron(Z,X),H4)
 B=np.kron(np.kron(J,I)+np.kron(Z,J),H4)
 diag=np.kron(np.kron(Z,Z),I4)
 z=np.loadtxt(P/'coeff_solution.txt',dtype=np.int64).reshape(t,t,2);F=(z[:,:,0],z[:,:,1]);need(np.all((F[0]**2+F[1]**2).sum(1)==4),'correction weight');need(np.all((F[0]**2+F[1]**2).sum(0)==4),'correction column weight')
 Mr=A-diag+F[0];Mi=np.eye(t,dtype=np.int64)+F[1];Nr=np.zeros_like(B);Ni=B
 m=(Mr,Mi);n=(Nr,Ni)
 for X0,w in [(m,14),(n,8)]:
  for G in [gram(X0),gram(adj(X0))]:need(np.array_equal(G[0],w*np.eye(t,dtype=np.int64)) and not G[1].any(),'coeff Gram')
 for x,y in [(m,n),(adj(m),adj(n))]:
  a=mul(x,adj(y));b=mul(y,adj(x));need(not (a[0]+b[0]).any() and not (a[1]+b[1]).any(),'mixed coefficient')
 S=A+np.sign(F[0]);need(np.array_equal(S,S.T),'symmetric support signs');need(np.all(abs(S)<=1),'disjoint supports');return A,B,diag,F,S

def seed(s):
 q=s-1;need(sp.isprime(q) and q%4==1,'prime seed');x=np.arange(q,dtype=np.int64);chi=np.array([0]+[1 if pow(j,(q-1)//2,q)==1 else -1 for j in range(1,q)],dtype=np.int64)
 need(chi.sum()==0 and all(chi@np.roll(chi,j)==-1 for j in range(1,q)),'seed character identities')
 C=np.ones((s,s),dtype=np.int8);C[0,0]=0;C[1:,1:]=chi[(x[None,:]-x[:,None])%q];need(np.array_equal(C,C.T),'seed symmetry');return C

def corner(C,S):
 s=len(C);domains=[np.ones((2,s),dtype=bool) for _ in range(t)];chosen={};nodes=0
 # select first vertex and sign, then forward check all signed character constraints
 def dfs(dom):
  nonlocal nodes
  nodes+=1
  if len(chosen)==t:return True
  k=min((i for i in range(t) if i not in chosen),key=lambda i:np.count_nonzero(dom[i]))
  for si,v in zip(*np.nonzero(dom[k])):
   sg=1 if si==0 else -1;chosen[k]=(int(v),sg);ds=[a.copy() for a in dom];ok=True
   for j in range(t):
    if j in chosen:continue
    ds[j][:,v]=False
    if S[k,j]:
     ds[j][0]&=(sg*C[v]==S[k,j]);ds[j][1]&=(-sg*C[v]==S[k,j])
    if not ds[j].any():ok=False;break
   if ok and dfs(ds):return True
   del chosen[k]
   if nodes>200000:break
  return False
 domains[0][:]=False;domains[0][0,0]=True
 need(dfs(domains),'corner search exhausted/bounded');print('corner nodes',nodes,flush=True);return [chosen[i][0] for i in range(t)],[chosen[i][1] for i in range(t)]

def local(A):
 P0,P1,Z,F,S=coeff();x=np.arange(p);chi=lambda q:np.array([0]+[1 if pow(j,(q-1)//2,q)==1 else -1 for j in range(1,q)],dtype=np.int64)
 D=np.where(x%5!=0,chi(5)[x%5],chi(13)[x%13]);need(np.array_equal(D,D[(-x)%p]) and D.sum()==0,'local character');c=np.array([D@np.roll(D,j) for j in range(p)]);# spectrum identity for lex character: 13I+64(I5 tensor J13)-13J
 need(np.array_equal(c,13*(x==0)+64*(x%5==0)-13),'lex correlation')
 Kr=np.repeat(A[None].astype(np.int64),p,axis=0);Ki=np.zeros_like(Kr)
 # diagonal blocks: phase i at zero, +/-1 on the other coordinates
 for i in range(t):Kr[:,i,i]=Z[i,i];Kr[0,i,i]=0;Ki[0,i,i]=1
 # active lex blocks: +/-1 at zero, imaginary phase on all other shifts
 ii,jj=np.nonzero(P0)
 for i,j in zip(ii,jj):Kr[:,i,j]=0;Kr[0,i,j]=P0[i,j];Ki[:,i,j]=P1[i,j]*D
 # sparse correction blocks: real seed phase at zero, imaginary phase elsewhere
 ii,jj=np.nonzero(F[0])
 for i,j in zip(ii,jj):Kr[:,i,j]=0;Kr[0,i,j]=int(np.sign(F[0][i,j]));Ki[:,i,j]=-F[1][i,j];Ki[0,i,j]=0
 need(np.all(Kr**2+Ki**2==1),'local phases');need(np.all((S==0)|(S==A)),'seed support')
 return Kr,Ki

def check_patch(Kr,Ki,A,s):
 I=np.eye(t,dtype=np.int64);Ar=A.astype(np.int64);Ai=I;Tr=Kr.sum(0);Ti=Ki.sum(0);Lr=Tr-Ar;Li=Ti-Ai
 need(np.all(Lr%64==0) and np.all(Li%64==0),'constant congruence');need(np.all((Lr//64).sum(0)%2==0) and np.all((Lr//64).sum(1)%2==0) and np.all((Li//64).sum(0)%2==0) and np.all((Li//64).sum(1)%2==0),'constant parity')
 for a,b,A0 in [(Kr,Ki,(Ar,Ai)),(Kr.transpose(0,2,1),-Ki.transpose(0,2,1),(Ar.T,-Ai.T))]:
  G0=gram(A0)
  for j in range(p):
   aa=np.roll(a,-j,axis=0);bb=np.roll(b,-j,axis=0)
   gr=np.einsum('gik,gjk->ij',a,aa)+np.einsum('gik,gjk->ij',b,bb)
   gi=np.einsum('gik,gjk->ij',b,aa)-np.einsum('gik,gjk->ij',a,bb)
   target=G0[0]-s*I+(s*I if j==0 else 0)
   need(np.all((gr-target)%M==0) and np.all((gi-G0[1])%M==0),f'local Gram shift {j}')
 print('PASS exact local Gram, both orientations',p*t*t,flush=True)

def run(n,rec=None,write=False):
 s=n//2-t*(p-1);need(s%128==118,'residue');C=seed(s);_,_,_,_,S=coeff()
 if rec is None:
  ids,sign=corner(C,S);rec=dict(N=n,s=s,ids=ids,signs=sign)
 else:ids,sign=rec['ids'],rec['signs']
 need(len(set(ids))==t and len(sign)==t and all(v in [-1,1] for v in sign),'corner certificate')
 sg=np.ones(s,dtype=np.int8);sg[ids]=sign;C=C*sg[:,None]*sg[None,:];order=ids+[i for i in range(s) if i not in set(ids)];C=C[np.ix_(order,order)];A=C[:t,:t];need(np.all((S==0)|(S==A)),'corner sign embedding');Kr,Ki=local(A);check_patch(Kr,Ki,A,s)
 if write:
  x=np.arange(p);ix=(x[None,:]-x[:,None])%p;kr=Kr[ix].transpose(2,0,3,1).reshape(t*p,t*p).astype(np.int8);ki=Ki[ix].transpose(2,0,3,1).reshape(t*p,t*p).astype(np.int8)
  # offpatch seed entries are real, seed imaginary part only its diagonal
  ar=np.block([[kr,np.repeat(C[:t,t:],p,axis=0)],[np.repeat(C[t:,:t],p,axis=1),C[t:,t:]]]);ai=np.zeros_like(ar);ai[:t*p,:t*p]=ki;ai[t*p:,t*p:]=np.eye(s-t,dtype=np.int8)
  need(ar.shape==(n//2,n//2) and np.all(ar.astype(np.int64)**2+ai.astype(np.int64)**2==1),'full phases')
  H=np.block([[ar-ai,ar+ai],[ar+ai,ai-ar]]);need(H.shape==(n,n) and np.all(abs(H)==1),'binary full matrix')
  for name,X in [('rows',H),('columns',H.T)]:np.packbits(X<0,axis=1,bitorder='little').tofile(P/f'{n}.{name}.packed')
  print('BUILT',n,flush=True)
 return rec
if __name__=='__main__':
 file=P/'certificates_236.json';data={} if '--search' in sys.argv else json.load(open(file));
 for n in [4076,7148]:
  rec=run(n,data.get(str(n)),'--write' in sys.argv);data[str(n)]=rec;json.dump(data,open(file,'w'),indent=2);print('PASS',n,rec,flush=True)

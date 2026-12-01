"""Conference inflation with weighted octonion coefficients, p=65, h=16.
All arithmetic checked on integer group shifts and full seed/corner.
"""
import numpy as np, json, sys, itertools as it, pathlib, sympy as sp
P=pathlib.Path(__file__).parent
p=65;h=16;t=32;M=128

def need(x,msg):
 if not bool(x):raise ValueError(msg)


def mul(x,y):
 if len(x)==1:return x*y
 h=len(x)//2;a,b=x[:h],x[h:];c,d=y[:h],y[h:]
 def conj(v):return v*np.array([1]+[-1]*(len(v)-1),dtype=np.int64)
 return np.r_[mul(a,c)-mul(conj(d),b),mul(d,a)+mul(b,conj(c))]

def coeff(t):
 I=np.eye(t,dtype=np.int64);E=np.array([np.column_stack([mul(I[i],I[j]) for j in range(t)]) for i in range(t)])
 need(np.all(np.sum(abs(E),axis=0)==1),'coefficient support partition')
 for i in range(t):
  for j in range(t):
   target=2*I if i==j else np.zeros_like(I)
   need(np.array_equal(E[i]@E[j].T+E[j]@E[i].T,target),'row coefficient identity')
   need(np.array_equal(E[i].T@E[j]+E[j].T@E[i],target),'column coefficient identity')
 A=E.sum(0);need(np.all(abs(A)==1) and np.array_equal(A@A.T,t*I),'coefficient Gram')
 return E,A.astype(np.int8)

def local():
 x=np.arange(p); cat=lambda q:np.array([0]+[1 if pow(i,(q-1)//2,q)==1 else -1 for i in range(1,q)],dtype=np.int64)
 a=cat(5)[x%5];b=cat(13)[x%13]
 # Lexicographic zero-diagonal character matrix: outer a, inner b.
 D13=np.where(x%5!=0,a,b)
 D5=np.where(x%13!=0,b,a)
 J=np.ones(p,dtype=np.int64);I=(x==0).astype(np.int64)
 return {'13+':I+D13,'13-':I-D13,'5+':I+D5,'5-':I-D5,'flip':2*I-J,'zero':J}

# A pair with equal coefficient weights w contributes k = 7w or 3w,
# flip contributes k=w. (r=1+4k). Inactive slots are constant J.
def layout(k):
 # weights 1 or 2; coefficient slot cost 2 per pair,1 per flip.
 choices=[]
 for b in range(5):
  for a in range(5-b):
   for c in range(9-2*(a+b)):
    for weights in it.product([1,2],repeat=a+b+c):
     if (7*sum(weights[:b])+3*sum(weights[b:b+a])+sum(weights[b+a:]))%32!=k%32:continue
     w=[]
     for z in weights[:b]:w.extend([('13+',z),('13-',z)])
     for z in weights[b:b+a]:w.extend([('5+',z),('5-',z)])
     for z in weights[b+a:]:w.append(('flip',z))
     choices.append(w)
 if not choices:return None
 return min(choices,key=lambda w:(sum(z for name,z in w),len(w),w))

def active(k):
 E,_=coeff(8);U={'1':np.eye(2,dtype=np.int64),'2':np.array([[1,1],[1,-1]],dtype=np.int64)};w=layout(k);Es=np.array([np.kron(E[i],U[str(z)]) for i,(name,z) in enumerate(w)],dtype=np.int64)
 B=Es.sum(axis=0);need(np.all(abs(B)<=1),'disjoint support')
 return w,Es,B

def conference(q):
 # prime fields, plus GF(125) explicitly if needed.
 if sp.isprime(q):
  x=np.arange(q);chi=np.array([0]+[1 if pow(i,(q-1)//2,q)==1 else -1 for i in range(1,q)],dtype=np.int8);Q=chi[(x[None,:]-x[:,None])%q]
  c=chi.astype(np.int64);need(c.sum()==0,'seed row sum')
  need(all(c@np.roll(c,j)==-1 for j in range(1,q)),'seed autocorrelation')
 elif q==125:
  # x^3+x+1 has no root in GF5 => irreducible.
  x=np.arange(q);dig=np.array([x%5,x//5%5,x//25]).T;pw=np.array([1,5,25]);dif=((dig[None,:,:]-dig[:,None,:])%5)@pw;sq=set()
  for a in dig[1:]:
   c=np.convolve(a,a)
   for k in (4,3):c[k-2]-=c[k];c[k-3]-=c[k]
   sq.add(int(c[:3]%5@pw))
  need(len(sq)==62 and 0 not in sq,'GF125 squares');chi=np.array([0]+[1 if i in sq else -1 for i in range(1,q)],dtype=np.int8);Q=chi[dif]
 else:raise ValueError('unsupported field')
 C=np.ones((q+1,q+1),dtype=np.int8);C[0,0]=0;C[1:,1:]=Q;need(np.array_equal(C,C.T),'symmetric seed');return C

def find_corner(C,B,tries=10000,seed=256):
 # active B support need only match across the two selected halves.
 rng=np.random.default_rng(seed);n=len(C);h=len(B);weights=np.count_nonzero(B,axis=0)
 for tr in range(tries):
  rows=rng.choice(n,h,replace=False);Q=C[rows];cols=[];sg=[];used=set(map(int,rows));ok=True
  # column sign may be flipped, preserving all conference equations.
  for j in np.argsort(-weights):
   ids=np.flatnonzero(B[:,j]);a=Q[ids];v=B[ids,j,None];good=np.flatnonzero(np.all(a==v,axis=0)|np.all(a==-v,axis=0));good=[int(i) for i in good if i not in used]
   if not good:ok=False;break
   col=good[0];used.add(col);cols.append((int(j),col));sg.append((int(j),int(a[0,col]*v[0,0])))
  if ok:
   cols=[v for j,v in sorted(cols)];sg=[v for j,v in sorted(sg)];return rows.tolist(),cols,sg,tr
 return None

def verify(rec,write=False):
 N=rec['N'];s=rec['s'];r=(s-1)%M;k=((r-1)//4)%32;w,Es,B=active(k);C=conference(s-1)
 rows=rec['rows'];cols=rec['cols'];sg=rec['signs'];need(len(rows)==len(cols)==len(sg)==h and len(set(rows+cols))==t and all(0<=i<s for i in rows+cols) and all(x in (-1,1) for x in sg),'certificate indices');C[:,cols]*=np.array(sg,dtype=np.int8)[None,:];C[cols,:]*=np.array(sg,dtype=np.int8)[:,None];rs=np.array(rec.get('row_signs',[1]*h),dtype=np.int8);C[:,rows]*=rs[None,:];C[rows,:]*=rs[:,None];order=rows+cols+[i for i in range(s) if i not in set(rows+cols)];C=C[np.ix_(order,order)]
 A=C[:t,:t].astype(np.int64);need(np.all((B==0)|(B==A[:h,h:])),'seed sign support');need(N==2*(s+t*(p-1)),'size')
 words=local();K=np.einsum('g,ij->gij',words['zero'],A,dtype=np.int64);v=np.arange(p);base=1-(v==0).astype(np.int64)
 for i in range(t):K[:,i,i]=base if i<h else -base
 for (name,z),E in zip(w,Es):
  ii,jj=np.nonzero(E)
  for i,j in zip(ii,jj):K[:,i,h+j]=E[i,j]*words[name];K[:,h+j,i]=E[i,j]*words[name]
 need(np.all(K[0].diagonal()==0) and np.all(abs(K[1:])==1),'patch zero diagonal and binary offdiag')
 need(np.all(abs(K[0][~np.eye(t,dtype=bool)])==1),'patch offdiag at zero')
 R=K.sum(axis=0);need(np.all((R-A)%64==0) and np.all(((R-A)//64).sum(axis=1)%2==0),'row-sum compatibility')
 for shift in range(p):
  G=np.einsum('gik,gjk->ij',K,K[(v+shift)%p],dtype=np.int64);T=A@A.T-r*np.eye(t,dtype=np.int64)+(r*np.eye(t,dtype=np.int64) if shift==0 else 0)
  need(np.all((G-T)%M==0),f'patch Gram shift {shift}')
 print('PASS patch',N,'seed',s,'r',r,'layout',w,'all shift checks',p*t*t,flush=True)
 if write:
  # The full binary Gram is checked independently by verify_packed.cpp.
  ix=(v[None,:]-v[:,None])%p;Kbig=K[ix].transpose(2,0,3,1).reshape(t*p,t*p).astype(np.int8)
  Cnew=np.block([[Kbig,np.repeat(C[:t,t:],p,axis=0)],[np.repeat(C[t:,:t],p,axis=1),C[t:,t:]]]);m=len(Cnew);need(2*m==N and np.array_equal(Cnew,Cnew.T),'full conference symmetry');need(np.all(Cnew.diagonal()==0),'conference diagonal');I=np.eye(m,dtype=np.int8)
  H=np.block([[Cnew+I,Cnew-I],[Cnew-I,-Cnew-I]]);need(np.all(abs(H)==1),'binary full matrix');
  for name,X in [('rows',H),('columns',H.T)]:np.packbits(X<0,axis=1,bitorder='little').tofile(P/f'{N}.{name}.packed')
  print('BUILT',N,flush=True)

if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('--write-packed',action='store_true');ap.add_argument('--order',type=int);ap.add_argument('--search',action='store_true');args=ap.parse_args()
 if args.search:
  for N in ([args.order] if args.order else [6652,8156,12532,13556,4348]):
   s=N//2-t*(p-1);k=((s-2)//4)%32;w,Es,B=active(k);C=conference(s-1);a=find_corner(C,B,tries=3000 if N!=4348 else 500)
   if a is None:print('NO CORNER within bounded search',N,flush=True);continue
   rows,cols,sg,tr=a;rec=dict(N=N,s=s,rows=rows,cols=cols,signs=sg,attempt=tr);verify(rec,args.write_packed);print(json.dumps(rec),flush=True)
 else:
  cert=json.loads((P/'weighted_certificates.json').read_text())
  for N,rec in cert.items():
   if args.order is None or args.order==int(N):verify(rec,args.write_packed)

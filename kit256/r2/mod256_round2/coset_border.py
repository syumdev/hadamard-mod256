import itertools,sys,json,collections,pathlib,numpy as np
from coset_parts import part
ROOT=pathlib.Path(__file__).resolve().parent
H4=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]],dtype=np.int64)
B=H4[:,1:];F=np.kron(H4,B);KROWS=1-2*((np.arange(1<<12)[:,None]>>np.arange(12))&1)
# sign of first coordinate of K fixed +1, since E,K rows may both be negated.
KROWS=KROWS[KROWS[:,0]==1];KLOOK={tuple(x):i for i,x in enumerate((KROWS@F.T)%256)}
BAL=np.array([*B.T,*(-B.T)]);E=np.array([np.concatenate(x) for x in itertools.product(BAL,repeat=4)])
# e balanced on every block of length4. Quotient from GS with Klein group reversal identity.
def Q(r):
 a,b,c,d=[v[np.arange(4)[:,None]^np.arange(4)] for v in r]
 return np.block([[a,-b,-c,-d],[b,a,-d,c],[c,d,a,-b],[d,-c,b,a]])
def find_clique(K,E):
 n=len(K)
 if n<12:return None
 adj=(K@K.T==0)&(E@E.T==0);adj=np.array([sum(1<<int(j) for j in np.flatnonzero(v)) for v in adj],dtype=object)
 def rec(cand,sol):
  if len(sol)==12:return sol
  if cand.bit_count()<12-len(sol):return None
  while cand:
   bit=cand&-cand;i=bit.bit_length()-1;cand^=bit
   if cand.bit_count()+1<12-len(sol):return None
   r=rec(int(adj[i])&cand,sol+[i])
   if r is not None:return r
  return None
 return rec((1<<n)-1,[])
def search(filename,p,kind='klein',d=2):
 cats,*_=part(p,kind,d);seen=set();counts=collections.Counter()
 for line in open(filename):
  m,kind,*masks=line.split();masks=np.array(list(map(int,masks)),dtype=np.int64);W=1-2*((masks[:,None,None]>>cats)&1);r=W.sum(axis=2);q=Q(r)
  # check exact quotient Gram on balanced space; actual correlation will be verified separately.
  C=(-E@q.T)%256;matches=[(i,KLOOK.get(tuple(v))) for i,v in enumerate(C)];matches=[(i,j) for i,j in matches if j is not None];counts[len(matches)]+=1
  if len(matches)<12:continue
  ei,ki=zip(*matches);es=E[list(ei)];ks=KROWS[list(ki)];s=find_clique(ks,es)
  if s is None:continue
  e=es[s];K=ks[s];assert np.all((q@e.T+F@K.T)%256==0) and np.array_equal(K@K.T,12*np.eye(12)) and np.array_equal(e@e.T,16*np.eye(12));out=dict(n=4*(4*p+3),p=p,kind=kind,d=d,masks=masks.tolist(),r=r.tolist(),E=e.tolist(),F=F.tolist(),K=K.tolist());print('FOUND',out,flush=True);json.dump(out,open(ROOT/'coset_certificate.json','w'),indent=2);return True
 print('counts',counts,flush=True);return False
if __name__=='__main__':search(sys.argv[1],int(sys.argv[2]))

"""SAT encoding (CaDiCaL) of the amicable partner M for fixed N (t x t), x = weight of N, y twos:
M_ij = +-1 on supp N, else 0 or +-2 with exactly (t-x-y) zeros per row and column;
MM^T = (x+4y) I, MN^T = NM^T (exact integer equations, pseudo-Boolean via adder trees).
Usage: satM.py N.json y out.cnf [zeroblocks]   -> writes CNF + var map (out.cnf.map.json)"""
import json, sys, itertools as it
N=json.load(open(sys.argv[1])); N=N['N'] if isinstance(N,dict) else N
t=len(N); y=int(sys.argv[2]); out=sys.argv[3]; zopt=sys.argv[4] if len(sys.argv)>4 else ''
x=sum(1 for v in N[0] if v); nz_per_row=t-x-y
nv=[0]; cl=[]
def new(): nv[0]+=1; return nv[0]
TRUE=new(); cl.append([TRUE])
def AND(a,b):
    if a==TRUE: return b
    if b==TRUE: return a
    c=new(); cl.extend([[-c,a],[-c,b],[c,-a,-b]]); return c
def XOR(a,b):
    c=new(); cl.extend([[-c,a,b],[-c,-a,-b],[c,-a,b],[c,a,-b]]); return c
def XOR3(a,b,c): return XOR(XOR(a,b),c)
def MAJ(a,b,c):
    d=new(); cl.extend([[-d,a,b],[-d,a,c],[-d,b,c],[d,-a,-b],[d,-a,-c],[d,-b,-c]]); return d
sig={}; z={}
for i in range(t):
    for j in range(t):
        sig[i,j]=new()
        z[i,j]=None if N[i][j] else new()
allowed=None
if zopt:  # zero cells restricted to given block pairs "bs:i-j,i-j" (block size bs)
    bs,pairs=zopt.split(':'); bs=int(bs); pr=[tuple(map(int,p.split('-'))) for p in pairs.split(',')]
    allowed={(i,j) for i in range(t) for j in range(t) if (i//bs,j//bs) in pr}
    for (i,j),v in z.items():
        if v is not None and (i,j) not in allowed: cl.append([-v])
def exactly(lits,k):
    # sequential counter exactly k
    n=len(lits); 
    # s[i][j]: among first i lits at least j true (j=1..k+1)
    prev=[TRUE]+[None]*(k+1)
    F=-TRUE
    prev=[TRUE]+[F]*(k+1)
    for l in lits:
        cur=[TRUE]
        for j in range(1,k+2):
            # cur_j = prev_j or (prev_{j-1} and l)
            a=prev[j]; b=prev[j-1]
            c=new()
            cl.extend([[-a,c] if a not in (F,) else [c,-c]])
            if b==TRUE: cl.append([-l,c])
            elif b!=F: cl.append([-b,-l,c])
            # c -> a or (b and l)
            if a==F and b==F: cl.append([-c])
            elif a==F: cl.extend([[-c,b] if b!=TRUE else [c,-c],[-c,l]])
            elif b==F: cl.append([-c,a])
            elif b==TRUE: cl.append([-c,a,l])
            else: cl.extend([[-c,a,b],[-c,a,l]])
            cur.append(c)
        prev=cur
    cl.append([prev[k]]); cl.append([-prev[k+1]])
for i in range(t):
    exactly([z[i,j] for j in range(t) if z[i,j] is not None],nz_per_row)
for j in range(t):
    exactly([z[i,j] for i in range(t) if z[i,j] is not None],nz_per_row)
def mag(i,j): return 1 if N[i][j] else 2
def nzl(i,j): return TRUE if z[i,j] is None else -z[i,j]
def colsum(bits):
    # bits: dict pos->list of literals ; returns list of literal per position (binary number)
    out=[]; pos=0
    bits={k:list(v) for k,v in bits.items()}
    while bits and pos<=max(bits):
        col=bits.pop(pos,[])
        while len(col)>=3:
            a,b,c=col.pop(),col.pop(),col.pop()
            col.insert(0,XOR3(a,b,c)); bits.setdefault(pos+1,[]).append(MAJ(a,b,c))
        if len(col)==2:
            a,b=col.pop(),col.pop(); col=[XOR(a,b)]; bits.setdefault(pos+1,[]).append(AND(a,b))
        out.append(col[0] if col else -TRUE); pos+=1
    return out
def lg(m): return {1:0,2:1,4:2,8:3}[m]
def equation(terms):
    """terms: (m, l, nz) meaning value m*(2l-1)*nz ; enforce sum = 0 via sum 2m(l&nz) = sum m nz"""
    L={}; R={}
    for m,l,nzz in terms:
        L.setdefault(lg(2*m),[]).append(AND(l,nzz)); R.setdefault(lg(m),[]).append(nzz)
    a=colsum(L); b=colsum(R); n=max(len(a),len(b)); a+=[-TRUE]*(n-len(a)); b+=[-TRUE]*(n-len(b))
    for p,q in zip(a,b): cl.extend([[-p,q],[p,-q]])
for i in range(t):
    for k in range(i+1,t):
        terms=[]
        for j in range(t):
            e=-XOR(sig[i,j],sig[k,j])
            terms.append((mag(i,j)*mag(k,j),e,AND(nzl(i,j),nzl(k,j))))
        equation(terms)
        terms=[]
        for j in range(t):
            if N[k][j]: terms.append((mag(i,j), sig[i,j] if N[k][j]>0 else -sig[i,j], nzl(i,j)))
            if N[i][j]: terms.append((mag(k,j), -sig[k,j] if N[i][j]>0 else sig[k,j], nzl(k,j)))
        equation(terms)
# symmetry breaking: first row/col signs of M on X cells can be normalised? (row/col sign changes act on N too) -> skip
cl=[c for c in cl if not (len(c)==2 and c[0]==-c[1])]
with open(out,'w') as f:
    f.write(f'p cnf {nv[0]} {len(cl)}\n')
    for c in cl: f.write(' '.join(map(str,c))+' 0\n')
json.dump(dict(t=t,N=N,y=y,sig={f'{i},{j}':v for (i,j),v in sig.items()},z={f'{i},{j}':v for (i,j),v in z.items()}),open(out+'.map.json','w'))
print('vars',nv[0],'clauses',len(cl))

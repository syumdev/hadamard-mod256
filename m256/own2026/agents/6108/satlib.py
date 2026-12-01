"""Shared CNF helpers (Tseitin gates, sequential-counter exactly-k, adder-tree PB equality)."""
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
def lg(m): return m.bit_length()-1
def equation(terms):
    """terms: (m, l, nz) meaning value m*(2l-1)*nz ; enforce sum = 0 via sum 2m(l&nz) = sum m nz"""
    L={}; R={}
    for m,l,nzz in terms:
        L.setdefault(lg(2*m),[]).append(AND(l,nzz)); R.setdefault(lg(m),[]).append(nzz)
    a=colsum(L); b=colsum(R); n=max(len(a),len(b)); a+=[-TRUE]*(n-len(a)); b+=[-TRUE]*(n-len(b))
    for p,q in zip(a,b): cl.extend([[-p,q],[p,-q]])

def write(out):
    global cl
    c2=[c for c in cl if not (len(c)==2 and c[0]==-c[1])]
    with open(out,'w') as f:
        f.write(f'p cnf {nv[0]} {len(c2)}\n')
        for c in c2: f.write(' '.join(map(str,c))+' 0\n')
    print('vars',nv[0],'clauses',len(c2))

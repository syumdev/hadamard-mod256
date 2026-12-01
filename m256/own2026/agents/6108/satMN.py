"""Joint SAT encoding of an amicable pair (M, N), t x t, for the Round-12 amicable patch:
cells typed X (N=+-1, M=+-1), Y2 (N=0, M=+-2), Y0 (N=M=0); exactly x X-cells and z=t-x-y Y0-cells
per row and column; NN^T = xI, MM^T = (x+4y)I, MN^T = NM^T (exact).  Symmetry breaking: first row
of N's support = first x columns.  Usage: satMN.py t x y out.cnf"""
import sys, json
sys.argv_ = sys.argv
t,x,y=map(int,sys.argv[1:4]); out=sys.argv[4]; zc=t-x-y
opts=sys.argv[5:]
coupled='coupled' in opts
sym=[o[4:] for o in opts if o.startswith('sym=')]
xsym=[int(o[5:]) for o in opts if o.startswith('xsym=')]
import satlib as S
X={};Z={};sg={};tau={}
for i in range(t):
    for j in range(t):
        X[i,j]=S.new(); Z[i,j]=S.new(); sg[i,j]=S.new(); tau[i,j]=S.new(); S.cl.append([-X[i,j],-Z[i,j]])
Y2={k:S.AND(-X[k],-Z[k]) for k in X}
for i in range(t):
    S.exactly([X[i,j] for j in range(t)],x); S.exactly([Z[i,j] for j in range(t)],zc)
for j in range(t):
    S.exactly([X[i,j] for i in range(t)],x); S.exactly([Z[i,j] for i in range(t)],zc)
if not sym and not xsym:
    for j in range(t): S.cl.append([X[0,j]] if j<x else [-X[0,j]])
def tie(a,b): S.cl.extend([[-a,b],[a,-b]])
if xsym:
    for j in range(t): pass
for mm in xsym:
    for i in range(t):
        for j in range(t):
            for V in (X,Z,sg,tau): tie(V[i,j],V[i^mm,j^mm])
for sy in sym:
    # sym=b:k  -> invariance under sigma: i -> b*(i//b) + (i+k) % b  (semiregular cyclic action)
    b,k=map(int,sy.split(':'))
    sgm=lambda i: b*(i//b)+(i%b+k)%b
    for i in range(t):
        for j in range(t):
            for V in (X,Z,sg,tau): tie(V[i,j],V[sgm(i),sgm(j)])
for i in range(t):
    for k in range(i+1,t):
        nnt=[(1,-S.XOR(tau[i,j],tau[k,j]),S.AND(X[i,j],X[k,j])) for j in range(t)]
        mmt=[]
        for j in range(t):
            e=-S.XOR(sg[i,j],sg[k,j])
            mmt+=[(1,e,S.AND(X[i,j],X[k,j])),(2,e,S.AND(X[i,j],Y2[k,j])),(2,e,S.AND(Y2[i,j],X[k,j])),(4,e,S.AND(Y2[i,j],Y2[k,j]))]
        if not coupled:
            S.equation(nnt); S.equation(mmt)
        else:
            # 3 MM^T + NN^T = 0 and NN^T even  <=>  MM^T + 43 NN^T == 0 (mod 256) for these weight ranges
            S.equation(nnt+mmt+[(2*m,l,z) for m,l,z in mmt])

            acc=None
            for _,_,z in nnt: acc=z if acc is None else S.XOR(acc,z)
            S.cl.append([-acc])
        # M_i.N_k - N_i.M_k = 0
        tm=[]
        for j in range(t):
            a=-S.XOR(sg[i,j],tau[k,j]); b=S.XOR(sg[k,j],tau[i,j])  # b = -(agreement)
            tm+=[(1,a,S.AND(X[i,j],X[k,j])),(2,a,S.AND(Y2[i,j],X[k,j])),(1,b,S.AND(X[k,j],X[i,j])),(2,b,S.AND(Y2[k,j],X[i,j]))]
        S.equation(tm)
S.write(out)
json.dump(dict(t=t,x=x,y=y,X={f'{i},{j}':v for (i,j),v in X.items()},Z={f'{i},{j}':v for (i,j),v in Z.items()},
   sg={f'{i},{j}':v for (i,j),v in sg.items()},tau={f'{i},{j}':v for (i,j),v in tau.items()}),open(out+'.map.json','w'))

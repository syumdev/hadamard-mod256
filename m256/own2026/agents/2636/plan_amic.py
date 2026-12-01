import sympy as sp, math
import sys; n=int(sys.argv[1]) if len(sys.argv)>1 else 9172
def pp(q): return q>1 and len(sp.factorint(q))==1
def seed(s):
    r=[]
    if s>=4 and pp(s-1) and (s-1)%4==3: r.append(('I',s-1))
    if s%2==0 and s//2-1>=5 and pp(s//2-1) and (s//2-1)%4==1: r.append(('II',s//2-1))
    return r
fams=[]
for p in range(129, 9172, 128):
    for a in sp.divisors(p):
        b=p//a
        if a>1 and b>1 and pp(a) and pp(b) and a%4==3 and b%4==3: fams.append((p,a,b))
print(fams)
out=[]
for p,a,b in fams:
    defect=(p%256==129)
    for t in range(2,60,2):
        s=n-t*(p-1)
        if s<4: break
        sd=seed(s)
        for x in range(0,t+1):
            if defect and x%2: continue
            for y in range(0,t-x+1):
                if ((b+1)*x+4*y-s)%256==0 and x+4*y>0:
                    out.append((t,p,a,b,x,y,s,sd))
for o in sorted(out): print(o)

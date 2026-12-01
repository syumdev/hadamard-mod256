import sympy as sp, math
T=[668,716,1916,2284,2292,2636,2884,3460,4844,6108,6644,9172]
def pp(q): return q>1 and len(sp.factorint(q))==1
def seed(s):
    if s>=4 and pp(s-1) and (s-1)%4==3: return ('I',s-1)
    if s%2==0 and s//2-1>=5 and pp(s//2-1) and (s//2-1)%4==1: return ('II',s//2-1)
fams=[]
for p in range(129, 12000, 128):
    for a in sp.divisors(p):
        b=p//a
        if a>1 and b>1 and pp(a) and pp(b) and a%4==3 and b%4==3: fams.append((p,a,b))
for n in T:
    out=[]
    for p,a,b in fams:
        defect = (p%256==129)
        for t in range(1,40):
            s=n-t*(p-1)
            if s<4: break
            sd=seed(s)
            if not sd: continue
            for x in range(0,t+1):
                if defect and (x%2 or t%2): continue
                for y in range(0,t-x+1):
                    if ((b+1)*x+4*y - s)%256==0 and x+4*y>0:
                        fixed=(x+y)*t
                        score=2*t*math.log2(s)+2*t-fixed
                        out.append((round(score,1),t,p,a,b,x,y,s,sd))
    out.sort(reverse=True)
    print(n, out[:4])

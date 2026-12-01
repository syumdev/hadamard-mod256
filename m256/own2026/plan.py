import sympy as sp, json
T=[668,716,1132,1388,1916,2092,2148,2284,2292,2636,3460,3732,4844,5732,6108,6644,9172,2884,4532,7828,10492]
def pp(q):
    f=sp.factorint(q); return len(f)==1
def paley(s):
    out=[]
    if s>=4 and pp(s-1) and (s-1)%4==3: out.append(('I',s-1))
    if s%2==0 and s//2-1>=5 and pp(s//2-1) and (s//2-1)%4==1: out.append(('II',s//2-1))
    return out
plan={}
for n in T:
    opts=[]
    for h in (1,2,4,8,16):
        t=2*h
        for p in range(129, n, 128):
            s=n-t*(p-1)
            if s<4: break
            sd=paley(s)
            if sd: opts.append((h,p,s,s%256,sd[0]))
    plan[n]=opts
    print(n, n%256, [(h,p,s) for h,p,s,_,_ in opts][:14])
json.dump(plan,open('plan.json','w'))

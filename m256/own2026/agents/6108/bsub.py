"""List multiplier subgroups H <= (Z/763)^* not containing -1 (and with), orbit counts on Z_2 x Z_763."""
import math, itertools as it
L=763
U=[u for u in range(1,L) if math.gcd(u,L)==1]
def gen(gs):
    S={1};f=[1]
    while f:
        x=f.pop()
        for g in gs:
            y=x*g%L
            if y not in S: S.add(y); f.append(y)
    return frozenset(S)
subs=set(gen([g]) for g in U)
subs|=set(gen([min(a-{1},default=1),min(b-{1},default=1)]) for a in list(subs) for b in list(subs))
subs|=set(gen(list(a)[:3]+list(b)[:3]) for a in list(subs) for b in list(subs))
out=[]
for H in subs:
    seen=set(); orb=0
    for x in range(L):
        if x in seen: continue
        orb+=1; seen|={x*h%L for h in H}
    # classes: orbits of <H,-1> on nonzero of Z2xZ763
    Hm=H|{(L-h)%L for h in H}
    seen=set(); cl=0
    for e in range(2):
        for x in range(L):
            if (e,x)==(0,0) or (e,x) in seen: continue
            cl+=1; seen|={(e,x*h%L) for h in Hm}
    out.append((len(H),2*orb,cl,(L-1) in H, sorted(H)[:3]))
for o in sorted(out,key=lambda z:z[1]):
    if o[1]<=40: print(o)
print('--- margins (no -1)')
for o in sorted(out,key=lambda z:-(4*z[1]-6*z[2])):
    if not o[3] and o[1]<=80: print(o, 'margin', 4*o[1]-6*o[2]-28)

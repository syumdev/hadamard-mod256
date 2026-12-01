import sys, math, itertools
t, s = int(sys.argv[1]), int(sys.argv[2]); l = t*s//math.gcd(t,s); N=t*s
U=[u for u in range(1,l) if math.gcd(u,l)==1]
def gen(gs):
    H={1}
    while True:
        new={h*g%l for h in H for g in gs}|H
        if new==H: return frozenset(H)
        H=new
cyc={}
for g in U: cyc.setdefault(gen([g]),g)
subs={}
for (A,a),(B,b) in itertools.combinations_with_replacement(list(cyc.items()),2):
    H=gen([a,b]); subs.setdefault(H,(a,b))
el=[(a,b) for a in range(t) for b in range(s)]
def norb(G):
    seen=set(); c=0
    for (a,b) in el:
        if (a,b) in seen: continue
        c+=1
        for h in G: seen.add(((a*h)%t,(b*h)%s))
    return c
out=[]
for H,gs in subs.items():
    if (l-1) in H: continue
    c=norb(H); Hn=gen(list(H)+[l-1]); R=norb(Hn)-1
    out.append((4*c-6*R, c, R, len(H), gs))
for o in sorted(out,reverse=True):
    if o[1]<=40: print(o)

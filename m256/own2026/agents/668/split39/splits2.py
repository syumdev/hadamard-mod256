# Two-group splits 167 = ma + mb for multigroup GS mod 256 (n=668): arithmetic of row sums and defect counts E.
# corr_a(u) = tau_a + 256 e_a(u); sum r_a^2 = 4 ma + tau_a (ma-1) + 256 E_a.  P2: r_ai - r_bi == c (mod 256) for all i.
# P3: sum_i (r_ai + r_bi) + 4(167-ma-mb) == 0 (mod 256)  (here 167-ma-mb = 0).
import itertools as it, math, collections
def tuples(m,tot):
    par=m%2; out=[]
    vals=[v for v in range(par,m+1,2)]
    for a in vals:
        if a*a>tot: break
        for b in vals:
            if b<a: continue
            if a*a+b*b>tot: break
            for c in vals:
                if c<b: continue
                rem=tot-a*a-b*b-c*c
                if rem<c*c: break
                d=int(round(math.isqrt(rem)))
                if d*d==rem and d<=m and d%2==par: out.append((a,b,c,d))
    return out
res=[]
for ma in range(38,130):
    mb=167-ma
    if mb<ma: break
    ta=(4*(ma-167))%256; tb=(4*(mb-167))%256
    if ta>128: ta-=256
    if tb>128: tb-=256
    for Ea in range(-64,65):
        Sa=4*ma+ta*(ma-1)+256*Ea
        if Sa<0: continue
        Ta=tuples(ma,Sa)
        if not Ta: continue
        for Eb in range(-64,65):
            Sb=4*mb+tb*(mb-1)+256*Eb
            if Sb<0: continue
            Tb=tuples(mb,Sb)
            if not Tb: continue
            ok=False
            for A in Ta:
                for sa in it.product([1,-1],repeat=4):
                    ra=[x*y for x,y in zip(A,sa)]
                    for B in Tb:
                        for perm in set(it.permutations(B)):
                            for sb in it.product([1,-1],repeat=4):
                                rb=[x*y for x,y in zip(perm,sb)]
                                d=[(x-y)%256 for x,y in zip(ra,rb)]
                                if len(set(d))==1 and (sum(ra)+sum(rb))%256==0:
                                    ok=(A,tuple(ra),tuple(rb)); break
                            if ok: break
                        if ok: break
                    if ok: break
                if ok: break
            if ok: res.append((ma,mb,ta,tb,Ea,Eb,ok)); 
for r in res: print(r)

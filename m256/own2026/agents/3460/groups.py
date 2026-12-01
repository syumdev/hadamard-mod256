import itertools as it, sys
def cyc(m): return [[(a+b)%m for b in range(m)] for a in range(m)]
def dih(k):  # elements (r,s): r^i s^j, index i+k*j
    el=[(i,j) for j in range(2) for i in range(k)]
    def mu(x,y):
        (i,j),(a,b)=x,y
        return ((i+(a if j==0 else -a))%k,(j+b)%2)
    return [[el.index(mu(x,y)) for y in el] for x in el]
def prod(A,B):
    m,n=len(A),len(B)
    return [[A[a//n][b//n]*n+B[a%n][b%n] for b in range(m*n)] for a in range(m*n)]
def dic3(): # Q12 = <a,b | a^6, b^2=a^3, b a b^-1 = a^-1>, elements a^i b^j
    el=[(i,j) for j in range(2) for i in range(6)]
    def mu(x,y):
        (i,j),(c,d)=x,y
        if j==0: return ((i+c)%6,d)
        # a^i b a^c b^d = a^i a^-c b b^d
        if d==0: return ((i-c)%6,1)
        return ((i-c+3)%6,0)
    return [[el.index(mu(x,y)) for y in el] for x in el]
def a4():
    import itertools
    perms=[p for p in itertools.permutations(range(4)) if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0]
    comp=lambda p,q: tuple(p[q[i]] for i in range(4))
    return [[perms.index(comp(p,q)) for q in perms] for p in perms]
G={'Z10':cyc(10),'D5':dih(5),'Z12':cyc(12),'D6':dih(6),'Z6xZ2':prod(cyc(6),cyc(2)),'Dic3':dic3(),'A4':a4(),
   'Z5':cyc(5),'Z6':cyc(6),'S3':dih(3),'Z8':cyc(8),'D4':dih(4),'Z4xZ2':prod(cyc(4),cyc(2)),'Z2^3':prod(prod(cyc(2),cyc(2)),cyc(2)),'Z9':cyc(9),'Z3xZ3':prod(cyc(3),cyc(3)),'Z7':cyc(7),'Z4':cyc(4),'Z2xZ2':prod(cyc(2),cyc(2))}
if __name__=='__main__':
    name,D,maxsol=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
    T=G[name]; print(len(T),D); [print(*r) for r in T]; print(maxsol)

"""Additive groups of products of finite fields F_q1 x ... x F_qk with cyclotomic orbit structure.
Elements are integers 0..p-1 (mixed radix over field element indices). For each factor, field
elements are encoded as integers 0..q-1 (base-ell digits of polynomial coefficients)."""
import numpy as np, itertools as it, sympy as sp
from functools import lru_cache

@lru_cache(None)
def field(q):
    """returns (add table, mul table, primitive element) for F_q, elements 0..q-1"""
    f = sp.factorint(q); assert len(f) == 1
    ell, k = next(iter(f.items()))
    if k == 1:
        x = np.arange(q)
        add = (x[:, None] + x[None, :]) % q; mul = (x[:, None] * x[None, :]) % q
    else:
        # find irreducible monic poly of degree k over F_ell
        X = sp.symbols('X')
        for coeffs in it.product(range(ell), repeat=k):
            poly = sp.Poly([1] + list(coeffs), X, modulus=ell)
            if poly.is_irreducible: break
        red = [int(c) % ell for c in poly.all_coeffs()]  # leading 1
        digits = np.array([[(e // ell ** i) % ell for i in range(k)] for e in range(q)])
        pw = ell ** np.arange(k)
        add = ((digits[:, None, :] + digits[None, :, :]) % ell) @ pw
        def pmul(a, b):
            prod = [0] * (2 * k - 1)
            for i in range(k):
                for j in range(k):
                    prod[i + j] = (prod[i + j] + a[i] * b[j]) % ell
            for d in range(2 * k - 2, k - 1, -1):
                c = prod[d]
                if c:
                    # X^k = -(red[1] X^{k-1} + ... + red[k])
                    for i in range(1, k + 1):
                        prod[d - i] = (prod[d - i] - c * red[i]) % ell
                    prod[d] = 0
            return prod[:k]
        mul = np.zeros((q, q), dtype=np.int64)
        for a in range(q):
            for b in range(q):
                mul[a, b] = int(np.dot(pmul(list(digits[a]), list(digits[b])), pw))
    # primitive element
    for g in range(2, q) if q > 2 else [1]:
        y, seen = 1, set()
        for _ in range(q - 1):
            y = mul[y, g]; seen.add(int(y))
        if len(seen) == q - 1: break
    if q == 2: g = 1
    if q == 3: g = 2
    return add, mul, g

def dlog(q):
    add, mul, g = field(q)
    L = np.full(q, -1); y = 1
    for e in range(q - 1):
        L[y] = e; y = mul[y, g]
    return L

class Group:
    def __init__(self, qs, es, diag=None):
        """qs: field sizes, es: cyclotomic index per factor (e | q-1). Orbit of x = (class_i(x_i))."""
        self.qs, self.es = list(qs), list(es); self.p = int(np.prod(qs))
        coords = np.array(list(it.product(*[range(q) for q in qs])))  # row-major, last fastest
        self.coords = coords
        self.cls = np.zeros((self.p, len(qs)), dtype=np.int64)
        for i, (q, e) in enumerate(zip(qs, es)):
            L = dlog(q); c = np.where(coords[:, i] == 0, 0, 1 + (L[coords[:, i]] % e))
            self.cls[:, i] = c
        radix = np.array([e + 1 for e in es])
        self.mult = np.cumprod(np.r_[1, radix[::-1][:-1]])[::-1]
        self.lab = self.cls @ self.mult
        self.k = int(np.prod(radix))
        # addition of group elements
        self.add = [field(q)[0] for q in qs]
        self.neg = [np.array([np.flatnonzero(field(q)[0][x] == 0)[0] for x in range(q)]) for q in qs]
        self.qmult = np.cumprod(np.r_[1, np.array(qs)[::-1][:-1]])[::-1]
    def plus(self, X, u):
        """X: array of element indices, u: element index -> indices of X+u"""
        cu = self.coords[u]; cx = self.coords[X]
        out = np.zeros(len(X), dtype=np.int64)
        for i, q in enumerate(self.qs):
            out += self.add[i][cx[:, i], cu[i]] * self.qmult[i]
        return out
    def negate(self, X):
        cx = self.coords[X]; out = np.zeros(len(X), dtype=np.int64)
        for i in range(len(self.qs)): out += self.neg[i][cx[:, i]] * self.qmult[i]
        return out
    def structure(self):
        """N[k,c,d] = #{x in class c : x+u in class d}, u representative of class k; also reps."""
        N = np.zeros((self.k, self.k, self.k), dtype=np.int64); reps = {}
        for u in range(self.p): reps.setdefault(int(self.lab[u]), u)
        X = np.arange(self.p)
        for kk, u in reps.items():
            Y = self.plus(X, u)
            np.add.at(N[kk], (self.lab[X], self.lab[Y]), 1)
        sizes = np.bincount(self.lab, minlength=self.k)
        return N, sizes, reps

class OrbitGroup(Group):
    """Same additive group, orbits of a general multiplier subgroup given by exponent-vector generators
    (generator g acts on coordinate i as multiplication by gamma_i ** g[i])."""
    def __init__(self, qs, gens):
        Group.__init__(self, qs, [1] * len(qs))
        self.gens = [list(g) for g in gens]
        mults = []
        for g in gens:
            img = np.zeros(self.p, dtype=np.int64)
            for i, q in enumerate(qs):
                add, mul, gam = field(q)
                c = 1
                for _ in range(g[i] % (q - 1)): c = mul[c, gam]
                img += mul[self.coords[:, i], c] * self.qmult[i]
            mults.append(img)
        lab = -np.ones(self.p, dtype=np.int64); k = 0
        for x in range(self.p):
            if lab[x] >= 0: continue
            stack = [x]; lab[x] = k
            while stack:
                y = stack.pop()
                for img in mults:
                    z = img[y]
                    if lab[z] < 0: lab[z] = k; stack.append(z)
            k += 1
        self.lab = lab; self.k = k

"""Simulate the Lean checkU condition for a generated D<n>.lean (parse arrays back from the file)."""
import re, sys, numpy as np, json
from fields import Group
def parse(n):
    s = open(f'../../lean/Ind/D{n}.lean').read()
    words = [np.array([1 if c == '+' else -1 for c in w]) for w in re.findall(r'inflToArr "([+-]*)"', s)]
    t = int(re.search(r'def cfD\d+ \(i j : Fin (\d+)\)', s).group(1))
    arr = lambda name: np.array([int(x) for x in re.search(r'def ' + name + r'D\d+ \(i j : Fin \d+\)[^#]*#\[([^\]]*)\]', s).group(1).split(',')]).reshape(t, t)
    sv = int(re.search(r'checkU wsD\d+ cfD\d+ sgD\d+ AcD\d+ (\d+) u', s).group(1))
    return words, arr('cf'), arr('sg'), arr('Af'), arr('Lc'), sv, t
def main(n):
    cert = json.load(open(f'wit/{n}.cert.json')); spec = cert['spec']; p = spec['p']
    words, cf, sg, A, L, s, t = parse(n)
    if 'qs' in spec:
        G = Group(spec['qs'], spec['es']); plus = lambda X, u: G.plus(X, u)
    else:
        plus = lambda X, u: (X + u) % p
    X = np.arange(p); m = len(words)
    tab = np.zeros((p, m, m), dtype=np.int64)
    for u in range(p):
        Y = plus(X, u)
        for a in range(m):
            for b in range(m): tab[u, a, b] = int(words[a][Y] @ words[b])
    AA = A @ A.T; bad = 0
    for u in range(p):
        for i in range(t):
            for j in range(t):
                lhs = sum(cf[i, l] * cf[j, l] * tab[u, sg[i, l], sg[j, l]] for l in range(t))
                rhs = AA[i, j] - (s if i == j else 0) + (s if (u == 0 and i == j) else 0)
                if (lhs - rhs) % 256: bad += 1
    sums = np.array([[cf[a, b] * words[sg[a, b]].sum() for b in range(t)] for a in range(t)])
    okL = np.array_equal(sums - A, 128 * L) and np.all(L.sum(axis=1) % 2 == 0)
    print(n, 'checkU failures', bad, 'L ok', okL)
for n in sys.argv[1:]: main(int(n))

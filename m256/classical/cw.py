"""Cooper-Wallis construction H(4tw) = sum_i E_i (x) W_i, streamed as packed rows.

  E_1..E_4: Goethals-Seidel arrays of the circulant T-matrices X_1..X_4 of order t
            (Sage convention: E1 = GS(X1,X2,X3,X4), E2 = GS(X2,-X1,X4,-X3),
             E3 = GS(X3,-X4,-X1,X2), E4 = GS(X4,X3,-X2,-X1)).
  W_1..W_4: Williamson-type matrices of order w: pairwise W_i W_j^T = W_j W_i^T and
            sum W_i W_i^T = 4w I. Sources: w = 1; Sage small cases; or the Turyn-type quadruple
            built here from the Paley conference matrix C of order q+1 = 2w (q = 1 mod 4 prime power)
            on PG(1,q) with points g^i (g primitive in GF(q^2)), which has the form [[X, Y], [Y, -X]]:
            W = (I+X, I-X, Y, Y) (Turyn).
All ingredients are checked exactly here before use; the output is judged only by mhcheck.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
SAGE_PY = HERE.parent.parent / "independent_audit" / ".venv" / "bin" / "python"
ING = HERE / "ingredients"
sys.path.insert(0, str(HERE))
from construct import factor_prime_power, poly_rem, irreducible, write_rows  # noqa: E402


def need(c, msg):
    if not c:
        raise ValueError(msg)


def circ(row):
    row = np.asarray(row, dtype=np.int64)
    n = len(row)
    idx = (np.arange(n)[None, :] - np.arange(n)[:, None]) % n
    return row[idx]


def back(n):
    return np.fliplr(np.eye(n, dtype=np.int64))


def gs(A, B, C, D):
    R = back(len(A))
    return np.block([[A, B @ R, C @ R, D @ R],
                     [-B @ R, A, -D.T @ R, C.T @ R],
                     [-C @ R, D.T @ R, A, -B.T @ R],
                     [-D @ R, -C.T @ R, B.T @ R, A]])


def sage_ingredient(kind, k):
    ING.mkdir(exist_ok=True)
    f = ING / f"{kind}{k}.json"
    if not f.exists():
        subprocess.run([str(SAGE_PY), str(HERE / "sage_ingredients.py"), kind, str(k), str(f)], check=True,
                       capture_output=True, timeout=1800)
    return json.loads(f.read_text())


KUMAR = ING / "kumar_d885022"  # github.com/vatskishan03/Hadamard @ d885022 (cited by the survey as [62])


def t_matrices(t):
    try:
        d = sage_ingredient("T", t)
    except subprocess.CalledProcessError:
        f = KUMAR / f"T{t}.txt"
        need(f.exists(), f"no T-matrices of order {t} (Sage or Kumar)")
        rows = [[{"0": 0, "+": 1, "-": -1}[c] for c in line.strip()] for line in f.read_text().split() if line.strip()]
        d = {"rows": rows, "provenance": f"Kumar repo d885022 t-matrices/T{t}.txt"}
    X = [circ(r) for r in d["rows"]]
    need(len(X) == 4 and all(x.shape == (t, t) for x in X), "T-matrices shape")
    need(all(np.isin(x, [-1, 0, 1]).all() for x in X), "T alphabet")
    S = sum(np.abs(x) for x in X)
    need(np.array_equal(S, np.ones((t, t), dtype=np.int64)), "T supports not a partition")
    need(np.array_equal(sum(x @ x.T for x in X), t * np.eye(t, dtype=np.int64)), "sum X X^T != tI")
    return X, d["provenance"]


# ---------------------------------------------------------------- GF(p^m) by polynomials

class Ext:
    def __init__(self, p, m):
        self.p, self.m = p, m
        for low in __import__("itertools").product(range(p), repeat=m):
            cand = list(low) + [1]
            if low[0] != 0 and irreducible(cand, p):
                self.mod = cand
                break

    def mul(self, a, b):
        p, m = self.p, self.m
        prod = [0] * (2 * m - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        prod[i + j] = (prod[i + j] + x * y) % p
        r = poly_rem(prod, self.mod, p)
        return tuple(r + [0] * (m - len(r)))

    def pow(self, a, e):
        r = self.one()
        while e:
            if e & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            e >>= 1
        return r

    def one(self):
        return tuple([1] + [0] * (self.m - 1))

    def sub(self, a, b):
        return tuple((x - y) % self.p for x, y in zip(a, b))


def turyn_wt(w):
    q = 2 * w - 1
    pk = factor_prime_power(q)
    need(pk is not None and q % 4 == 1, f"2w-1 = {q} is not a prime power = 1 mod 4")
    p, k = pk
    F = Ext(p, 2 * k)  # GF(q^2)
    Q2 = q * q - 1
    primes = list(sp.factorint(Q2))
    g = None
    for cand in __import__("itertools").product(range(p), repeat=2 * k):
        x = tuple(cand)
        if not any(x):
            continue
        if all(F.pow(x, Q2 // r) != F.one() for r in primes):
            g = x
            break
    need(g is not None, "no primitive element")
    u = F.pow(g, q - 1)
    eps_inv = F.pow(g, Q2 - (q + 1) // 2)
    one = F.one()
    minus_one = tuple([p - 1] + [0] * (2 * k - 1))
    e = np.zeros(q + 1, dtype=np.int64)
    gk, uk = one, one
    for kk in range(q + 1):
        E = F.mul(F.mul(gk, F.sub(uk, one)), eps_inv)
        if any(E):
            c = F.pow(E, (q - 1) // 2)
            need(c in (one, minus_one), "E(k) not in GF(q)")
            e[kk] = 1 if c == one else -1
        gk, uk = F.mul(gk, g), F.mul(uk, u)
    # Points z_i = g^i (i < q+1) of PG(1,q); D(z_i, z_j) = N(g)^i E(j-i) with N(g) a nonsquare, and
    # E(d + q + 1) = N(g) E(d). Hence C[i,j] = (-1)^i e'(j-i), e'(d) = e[d] (d >= 0), -e[d+q+1] (d < 0).
    # Splitting the index range into halves of size w gives C = [[X, Y], [Y, -X]].
    m = q + 1
    i = np.arange(m)
    d = i[None, :] - i[:, None]
    C = np.where(d >= 0, e[d % m], -e[d % m]) * np.where(i % 2 == 0, 1, -1)[:, None]
    need(np.array_equal(C, C.T), "conference matrix not symmetric")
    need(np.array_equal(C @ C.T, q * np.eye(m, dtype=np.int64)), "C C^T != qI")
    X, Y = C[:w, :w], C[:w, w:]
    need(np.array_equal(C[w:, :w], Y) and np.array_equal(C[w:, w:], -X), "C not of form [[X,Y],[Y,-X]]")
    I = np.eye(w, dtype=np.int64)
    W = [I + X, I - X, Y, Y]
    return W, {"source": "turyn-type from Paley conference on PG(1,q)", "q": q, "p": p, "k": k,
               "modulus_low_first": F.mod, "primitive": list(g), "e": e.tolist()}


def wt(w, src):
    if w == 1:
        one = np.ones((1, 1), dtype=np.int64)
        W, info = [one] * 4, {"source": "trivial w=1"}
    elif src == "turyn":
        W, info = turyn_wt(w)
    elif src == "kumar":
        d = json.loads((KUMAR / f"WT{w}.json").read_text())
        need(d["order"] == w and d["construction"] == "bordered-williamson-type", "unexpected Kumar WT file")
        x = [np.array([1 if c == "+" else -1 for c in sq], dtype=np.int64) for sq in d["sequences"]]
        m = w - 1
        M = [circ(v) for v in x]
        M[0] = M[0] @ back(m)
        r = [int(v.sum()) for v in x]
        j = [k for k in range(4) if abs(r[k]) == 2]
        need(len(j) == 1 and all(r[k] == 0 for k in range(4) if k != j[0]), "Kumar WT row sums")
        j, sgn = j[0], r[j[0]] // 2
        W = []
        for k in range(4):
            b, c = (-sgn, -1) if k == j else (sgn, 1)
            top = np.concatenate([[1], b * np.ones(m, dtype=np.int64)])
            bot = np.concatenate([c * np.ones((m, 1), dtype=np.int64), M[k]], axis=1)
            W.append(np.vstack([top, bot]))
        info = {"source": "Kumar repo d885022 williamson-type/WT%d.json (bordered, Z_%d)" % (w, m),
                "sequences": d["sequences"]}
    else:
        d = sage_ingredient("W", w)
        W, info = [circ(r) for r in d["rows"]], {"source": d["provenance"], "rows": d["rows"]}
    need(all(x.shape == (w, w) and np.isin(x, [-1, 1]).all() for x in W), "WT shape/alphabet")
    need(np.array_equal(sum(x @ x.T for x in W), 4 * w * np.eye(w, dtype=np.int64)), "sum W W^T != 4wI")
    for i in range(4):
        for j in range(i + 1, 4):
            need(np.array_equal(W[i] @ W[j].T, W[j] @ W[i].T), f"W{i}, W{j} not amicable")
    return W, info


def choose(n):
    opts = json.loads((HERE / "large_options.json").read_text())[str(n)][1]
    need(opts, f"no Cooper-Wallis option with available ingredients for {n}")
    rank = {"turyn": 0, "sage": 1, "one": 2}
    return sorted(opts, key=lambda o: (rank[o[2]], o[0]))[0]


def build(n, out, option=None):
    t, w, src = option or choose(n)
    need(4 * t * w == n, "4tw != n")
    X, tprov = t_matrices(t)
    E = [gs(X[0], X[1], X[2], X[3]), gs(X[1], -X[0], X[3], -X[2]),
         gs(X[2], -X[3], -X[0], X[1]), gs(X[3], X[2], -X[1], -X[0])]
    need(np.array_equal(sum(np.abs(e) for e in E), np.ones((4 * t, 4 * t), dtype=np.int64)),
         "E supports not a partition")
    W, winfo = wt(w, src)
    W16 = [x.astype(np.int16) for x in W]
    with open(out, "wb") as f:
        for a in range(4 * t):
            row = sum(np.kron(E[i][a].astype(np.int16)[None, :], W16[i]) for i in range(4))
            need(np.all(np.abs(row) == 1), "non-binary output row")
            write_rows(f, row.astype(np.int8))
    return {"method": "cooper-wallis", "t": t, "w": w, "T_source": tprov, "WT": winfo}

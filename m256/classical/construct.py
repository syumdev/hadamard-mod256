#!/usr/bin/env python3
"""Streaming constructors for the classical (ordinary Hadamard) M256 base inputs.

Every constructor writes raw packed rows (n rows of ceil(n/8) bytes, LSB-first, bit = 1 iff the
entry is -1), the format read by `mhcheck --packed N`. No constructor is trusted: the written
matrix is judged only by mhcheck. Constructors never allocate a dense n x n integer matrix for
large n; they emit row blocks.

Methods
  paley   Paley I (n = q+1, q = 3 mod 4) / Paley II (n = 2(q+1), q = 1 mod 4) over GF(q),
          q = p^k, with our own field arithmetic (irreducible modulus checked exhaustively).
  png     a published matrix image (math74.com archive cited by arXiv:2610.27175v2), decoded with
          Pillow; light pixel = +1.
  cw      Cooper-Wallis: GS-arrays E_1..E_4 of T-matrices of order t, H = sum_i E_i (x) W_i
          with Williamson-type matrices W_i of order w (see cw.py).
"""
from __future__ import annotations

import itertools
import sys

import numpy as np


# ---------------------------------------------------------------- finite fields

def factor_prime_power(q):
    for p in range(2, q + 1):
        if q % p == 0:
            k, r = 0, q
            while r % p == 0:
                r //= p
                k += 1
            return (p, k) if r == 1 else None
    return None


def poly_rem(a, m, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        c = a[-1]
        sh = len(a) - 1 - dm
        for i, mc in enumerate(m):
            a[sh + i] = (a[sh + i] - c * mc) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def irreducible(m, p):
    """Monic m (low degree first) is irreducible over GF(p): no monic factor of degree <= e/2."""
    e = len(m) - 1
    for k in range(1, e // 2 + 1):
        for low in itertools.product(range(p), repeat=k):
            if not poly_rem(m, list(low) + [1], p):
                return False
    return True


class Field:
    """GF(p^k). Element index = sum_i c_i p^i for coefficients c_0..c_{k-1} (low degree first)."""

    def __init__(self, p, k):
        self.p, self.k, self.q = p, k, p ** k
        self.mod = None
        if k > 1:
            for low in itertools.product(range(p), repeat=k):
                cand = list(low) + [1]
                if low[0] != 0 and irreducible(cand, p):
                    self.mod = cand
                    break
            if self.mod is None:
                raise ArithmeticError("no irreducible polynomial found")
        q = self.q
        idx = np.arange(q)
        self.digits = np.stack([(idx // p ** i) % p for i in range(k)], axis=1)  # q x k
        self.pw = p ** np.arange(k)

    def mul(self, a, b):
        p, k = self.p, self.k
        if k == 1:
            return a * b % p
        da = [(a // p ** i) % p for i in range(k)]
        db = [(b // p ** i) % p for i in range(k)]
        prod = [0] * (2 * k - 1)
        for i, x in enumerate(da):
            if x:
                for j, y in enumerate(db):
                    prod[i + j] = (prod[i + j] + x * y) % p
        r = poly_rem(prod, self.mod, p)
        return sum(c * p ** i for i, c in enumerate(r))

    def chi(self):
        """Quadratic character on element indices: 0 at 0, +1 on nonzero squares, -1 otherwise."""
        q = self.q
        ch = -np.ones(q, dtype=np.int8)
        ch[0] = 0
        for x in range(1, q):
            ch[self.mul(x, x)] = 1
        if int((ch == 1).sum()) != (q - 1) // 2:
            raise ArithmeticError("square count wrong: modulus not irreducible?")
        return ch

    def sub_index(self, x):
        """Indices of (y - x) for all y, as an array over y."""
        if self.k == 1:
            return (np.arange(self.q) - x) % self.q
        d = (self.digits - self.digits[x]) % self.p
        return d @ self.pw


# ---------------------------------------------------------------- writers

def write_rows(f, block):
    """block: int8 array of +-1 rows."""
    np.packbits(block < 0, axis=1, bitorder="little").tofile(f)


def paley(n, out):
    """Write Paley I or II of order n. Returns the recipe dict."""
    q1, q2 = n - 1, n // 2 - 1
    pk1 = factor_prime_power(q1) if q1 % 4 == 3 else None
    pk2 = factor_prime_power(q2) if (n % 2 == 0 and q2 % 4 == 1) else None
    if pk1:
        typ, q, (p, k) = "I", q1, pk1
    elif pk2:
        typ, q, (p, k) = "II", q2, pk2
    else:
        raise ValueError(f"{n} is not a Paley order")
    F = Field(p, k)
    ch = F.chi()
    B = 256
    with open(out, "wb") as f:
        if typ == "I":
            # H = I + S, S[0,1:] = 1, S[1:,0] = -1, S[1:,1:] = Q, Q[x,y] = chi(y - x)
            row0 = np.ones((1, n), dtype=np.int8)
            write_rows(f, row0)
            for lo in range(0, q, B):
                xs = range(lo, min(q, lo + B))
                blk = np.empty((len(xs), n), dtype=np.int8)
                for r, x in enumerate(xs):
                    blk[r, 0] = -1
                    blk[r, 1:] = ch[F.sub_index(x)]
                    blk[r, 1 + x] = 1  # chi(0) = 0, plus identity
                write_rows(f, blk)
        else:
            # S symmetric conference of order q+1: S[0,1:] = S[1:,0] = 1, S[1:,1:] = Q.
            # H = S (x) [[1,1],[1,-1]] + I (x) [[1,-1],[-1,-1]]
            A = np.array([[1, 1], [1, -1]], dtype=np.int8)
            Bm = np.array([[1, -1], [-1, -1]], dtype=np.int8)
            m = q + 1
            for lo in range(0, m, B // 2):
                rs = range(lo, min(m, lo + B // 2))
                blk = np.empty((2 * len(rs), n), dtype=np.int8)
                for r, x in enumerate(rs):
                    if x == 0:
                        srow = np.ones(m, dtype=np.int8)
                        srow[0] = 0
                    else:
                        srow = np.empty(m, dtype=np.int8)
                        srow[0] = 1
                        srow[1:] = ch[F.sub_index(x - 1)]
                    for a in range(2):
                        row = np.kron(srow, A[a])
                        row[2 * x:2 * x + 2] = Bm[a]  # S[x,x] = 0
                        blk[2 * r + a] = row
                write_rows(f, blk)
    return {"method": "paley", "type": typ, "q": q, "p": p, "k": k, "modulus_low_first": F.mod}


def png(n, path, out):
    from PIL import Image
    im = Image.open(path)
    im.load()
    scale = 1
    if im.size != (n, n):
        w, h = im.size
        if w == h and w % n == 0:
            scale = w // n  # small orders are published magnified; each cell must be uniform
        else:
            raise ValueError(f"PNG is {im.size}, expected {n}x{n}")
    if im.mode == "P":
        pal = im.getpalette()[:6]
        lum = [sum(pal[0:3]), sum(pal[3:6])]
        a = np.asarray(im, dtype=np.uint8)
        if not np.all((a == 0) | (a == 1)):
            raise ValueError("palette image uses more than two colours")
        light = 0 if lum[0] > lum[1] else 1
        M = np.where(a == light, 1, -1).astype(np.int8)
    elif im.mode in ("1", "L"):
        a = np.asarray(im.convert("L"), dtype=np.uint8)
        vals = np.unique(a)
        if len(vals) > 2:
            raise ValueError(f"grayscale image has {len(vals)} levels")
        M = np.where(a == vals.max(), 1, -1).astype(np.int8)
    else:
        raise ValueError(f"unsupported PNG mode {im.mode}")
    if scale > 1:
        cells = M.reshape(n, scale, n, scale)
        if not np.all(cells == cells[:, :1, :, :1]):
            raise ValueError(f"magnified PNG (x{scale}) has non-uniform cells")
        M = np.ascontiguousarray(cells[:, 0, :, 0])
    with open(out, "wb") as f:
        write_rows(f, M)
    return {"method": "png", "png_mode": im.mode, "png_scale": scale}


if __name__ == "__main__":
    n, out = int(sys.argv[1]), sys.argv[2]
    print(paley(n, out))

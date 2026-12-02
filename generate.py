#!/usr/bin/env python3
"""Build a +-1 matrix H of any order n divisible by 4 with H H^T = H^T H = n I (mod 256).

    python3 generate.py                 ask for a size and go
    python3 generate.py 684             build, check every pair of rows and columns, save H_684.npy
    python3 generate.py 684 --explain   only show how it would be built
    python3 generate.py 684 --view      also write H_684.html: click two rows to see their dot product
    python3 generate.py 12 --print      print the matrix

Needs numpy; sympy, scipy and pillow for some sizes (pip install -r requirements.txt).
The construction is the one in the paper: Sylvester doubling, the composition lemma, 1003 base orders.
"""
import argparse, csv, hashlib, json, shutil, subprocess, sys, tempfile, time, urllib.request
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
CL, DATA = ROOT / 'm256' / 'classical', ROOT / 'm256' / 'generator'
BUILD = ROOT / 'build' / 'generator'
M = 256


class CannotBuild(Exception):
    pass


# ------------------------------------------------------------------ tables

def load_tables():
    base = {int(r['order']): r for r in csv.DictReader((ROOT / 'kit256/base_certificate_index.csv').open())}
    ledger = {int(r['residue']): (int(r['cores']), int(r['deleted'])) for r in
              csv.DictReader((ROOT / 'kit256/induction_ledger.csv').open())}
    return base, ledger


def classical_results():
    out = {}
    for f in ('results.jsonl', 'results_cw.jsonl'):
        for line in (CL / f).open():
            r = json.loads(line)
            if r['status'] == 'PASS':
                out.setdefault(r['order'], r)
    return out


# ------------------------------------------------------------------ plan

def plan(n, base, ledger):
    """List of steps from a base order up to n, plus the set of base orders used."""
    if n < 4 or n % 4:
        raise CannotBuild('the size must be a positive multiple of 4')
    doublings, m = 0, n
    while m % 8 == 0:
        m //= 2
        doublings += 1
    steps, used = [], set()
    while m not in base:
        a = m % M
        b, d = ledger[a]
        x = m - (b - 1) * (a - d) + d      # b-1 pieces of order a and one of order x, corners deleted
        assert x % M == a and a <= x < m
        steps.append(('glue', m, a, b, d, x))
        used.add(a)
        m = x
    used.add(m)
    steps.append(('base', m))
    steps.reverse()
    if doublings:
        steps.append(('double', n, doublings))
    return steps, used


def explain(n, steps, base):
    res = classical_results()
    kind = lambda k: ('an ordinary Hadamard matrix (%s)' % {'paley': 'Paley', 'png': 'published', 'cw': 'classical construction'}
                      [res[k]['method']] if k in res else 'a modular certificate: ' + base[k]['construction'])
    out = []
    for s in steps:
        if s[0] == 'base':
            out.append(f'start with base order {s[1]}: {kind(s[1])}')
        elif s[0] == 'glue':
            _, m, a, b, d, x = s
            out.append(f'glue {b} matrices ({b-1} of order {a}, one of order {x}) with a {d}x{d} corner removed '
                       f'from each: {b-1}*{a-d} + {x-d} = {m}')
        else:
            out.append(f'double {s[2]} time(s) (Sylvester): {s[1] >> s[2]} -> {s[1]}')
    return out


# ------------------------------------------------------------------ base matrices

def unpack(path, n):
    b = np.fromfile(path, np.uint8).reshape(n, (n + 7) // 8)
    return 1 - 2 * np.unpackbits(b, axis=1, bitorder='little')[:, :n].astype(np.int8)


def sha256(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def gs_word_matrix(n):
    d = json.loads((CL / 'gs_words' / f'{n}.json').read_text())
    G = d['group']
    W = [np.array([1 if c == '+' else -1 for c in w], np.int8) for w in d['words']]
    L = int(np.prod(G))
    co = np.stack(np.unravel_index(np.arange(L), G), 1)
    diff = np.zeros((L, L), np.int64)
    for k, g in enumerate(G):
        diff = diff * g + (co[None, :, k] - co[:, None, k]) % g
    A, B, C, D = (w[diff] for w in W)
    rev = np.arange(L)[::-1]
    R = lambda X: X[:, rev]
    return np.block([[A, R(B), R(C), R(D)], [-R(B), A, -R(D.T), R(C.T)],
                     [-R(C), R(D.T), A, -R(B.T)], [-R(D), -R(C.T), R(B.T), A]]).astype(np.int8)


def is_hadamard(H):
    return gcd_gram(H) == 0


def classical(n, rec, offline):
    sys.path.insert(0, str(CL))
    BUILD.mkdir(parents=True, exist_ok=True)
    out = BUILD / f'{n}.packed'
    method = rec['method']
    if method == 'paley':
        import construct
        construct.paley(n, out)
        return unpack(out, n)
    if method == 'cw':
        import cw, large
        shipped = lambda kind, k: json.loads((CL / 'ingredients' / f'{kind}{k}.json').read_text())

        def ingredient(kind, k):                # use shipped data only; never call Sage
            try:
                return shipped(kind, k)
            except FileNotFoundError:
                raise subprocess.CalledProcessError(1, 'sage')
        cw.sage_ingredient = ingredient
        large.build(n, out)
        if sha256(out) != rec['sha256_packed_rows']:
            raise CannotBuild(f'matrix of order {n} does not match its recorded sha256')
        return unpack(out, n)
    small = DATA / f'{n}.packed.xz'
    if small.exists():
        import lzma
        out.write_bytes(lzma.decompress(small.read_bytes()))
    else:
        if (CL / 'gs_words' / f'{n}.json').exists():
            H = gs_word_matrix(n)
            if is_hadamard(H):
                return H
        if offline:
            raise CannotBuild(f'order {n} needs a published matrix from math74.com; run without --offline')
        import construct
        url = rec['png_url']
        print(f'    downloading the published matrix of order {n} from {url}')
        img = BUILD / f'{n}.png'
        try:
            req = urllib.request.Request(url, headers={'User-Agent': 'hadamard-mod256'})
            img.write_bytes(urllib.request.urlopen(req, timeout=120).read())
        except Exception as e:
            raise CannotBuild(f'could not download the published matrix of order {n} ({e})')
        construct.png(n, img, out)
    if sha256(out) != rec['sha256_packed_rows']:
        raise CannotBuild(f'matrix of order {n} does not match its recorded sha256')
    return unpack(out, n)


def modular(n):
    """Run the kit's builder on a private copy, so kit256/ itself is never modified."""
    BUILD.mkdir(parents=True, exist_ok=True)
    out = (BUILD / f'{n}.packed').resolve()
    with tempfile.TemporaryDirectory() as t:
        w = Path(t) / 'kit'
        shutil.copytree(ROOT / 'kit256', w, ignore=shutil.ignore_patterns('*.log', 'fresh_logs', 'lean_starter', '__pycache__'))
        p = subprocess.run([sys.executable, 'build_witness.py', str(n), str(out)], cwd=w, capture_output=True, text=True)
    if p.returncode:
        raise CannotBuild(f'builder for base order {n} failed:\n' + p.stderr[-800:])
    return unpack(out, n)


def base_matrix(n, base, offline):
    rec = classical_results().get(n)
    if base[n]['classification'] == 'classical existence':
        return classical(n, rec, offline)
    return modular(n)


# ------------------------------------------------------------------ the three construction rules

def normalize(H, d):
    """Signed row/column changes that make the leading d x d corner [1] or [[1,1],[1,-1]]."""
    H = H * H[0][None, :]
    H = H * H[:, 0][:, None]
    if d == 2:
        c = int(np.flatnonzero(H[1] == -1)[0])
        if c != 1:
            H = H.copy()
            H[:, [1, c]] = H[:, [c, 1]]
    return H


def coupling(a):
    for z in json.loads((ROOT / 'm256/reports/couplings.json').read_text()):
        if z['residue'] == a:
            return np.array(z['P'], np.int64), z['b'], z['d']
    raise CannotBuild(f'no coupling for residue {a}')


def glue(Ha, Hx, a):
    """Composition lemma: b-1 copies of Ha and one Hx, joined along a (b,d)-coupling."""
    P, b, d = coupling(a)
    Ad = np.array([[1]]) if d == 1 else np.array([[1, 1], [1, -1]])
    parts = []
    for H in (normalize(Ha, d), normalize(Hx, d)):
        E = H[d:, :d].astype(np.int64) @ Ad // d               # rows are signed unit vectors
        k = np.abs(E).argmax(1)
        parts.append((H[:d, d:], H[d:, d:], k, E[np.arange(len(E)), k].astype(np.int8)))
    seq = [parts[0]] * (b - 1) + [parts[1]]
    size = [p[1].shape[0] for p in seq]
    edge = np.r_[0, np.cumsum(size)]
    out = np.empty((edge[-1], edge[-1]), np.int8)
    for i, (_, D, k, s) in enumerate(seq):
        top = np.concatenate([(P[i*d:(i+1)*d, j*d:(j+1)*d] @ seq[j][0]).astype(np.int8) for j in range(b)], axis=1)
        out[edge[i]:edge[i+1]] = s[:, None] * top[k]
        out[edge[i]:edge[i+1], edge[i]:edge[i+1]] = D
    return out


def double(H):
    return np.block([[H, H], [H, -H]])


def build(n, offline=False, log=print):
    base, ledger = load_tables()
    steps, _ = plan(n, base, ledger)
    cache, H = {}, None

    def get(k):
        if k not in cache:
            t = time.time()
            cache[k] = base_matrix(k, base, offline)
            log(f'    base matrix {k} ready ({time.time()-t:.1f} s)')
        return cache[k]
    for s, line in zip(steps, explain(n, steps, base)):
        log('  ' + line)
        if s[0] == 'base':
            H = get(s[1])
        elif s[0] == 'glue':
            H = glue(get(s[2]), H, s[2])
        else:
            for _ in range(s[2]):
                H = double(H)
    return H


# ------------------------------------------------------------------ check (independent of how H was built)

def gcd_gram(H):
    """gcd of all dot products of two different rows (0 means every one is exactly 0). Exact: n < 2^24."""
    n, g, B = len(H), 0, 1024
    F = H.astype(np.float32)
    for lo in range(0, n, B):
        G = (F[lo:lo+B] @ F[lo:].T).astype(np.int64)
        i = np.arange(G.shape[0])
        G[i, i] = 0
        g = int(np.gcd(g, np.gcd.reduce(np.abs(G), axis=None)))
    return g


def check(H):
    n = len(H)
    if H.shape != (n, n) or not np.isin(H, (-1, 1)).all():
        return None
    return gcd_gram(H), gcd_gram(H.T)


# ------------------------------------------------------------------ viewer

def view(H, path):
    import base64
    n = len(H)
    bits = base64.b64encode(np.packbits((H < 0), axis=1, bitorder='little').tobytes()).decode()
    path.write_text((DATA / 'viewer.html').read_text().replace('__N__', str(n)).replace('__BITS__', bits))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('n', type=int, nargs='?')
    ap.add_argument('--explain', action='store_true', help='show the recipe and stop')
    ap.add_argument('--view', action='store_true', help='write an HTML page to explore the matrix')
    ap.add_argument('--print', action='store_true', dest='show', help='print the matrix')
    ap.add_argument('--offline', action='store_true', help='never download a published matrix')
    ap.add_argument('--no-save', action='store_true')
    ap.add_argument('--max', type=int, default=12000, help='refuse larger sizes (memory is n*n bytes and more)')
    a = ap.parse_args()
    if a.n is None:
        try:
            a.n = int(input('Size n (a multiple of 4, for example 684): '))
        except (ValueError, EOFError):
            sys.exit('please give a whole number')
        a.view = a.n <= 2000
    try:
        base, ledger = load_tables()
        steps, _ = plan(a.n, base, ledger)
        print(f'Order {a.n}:')
        if a.explain:
            print('\n'.join('  ' + x for x in explain(a.n, steps, base)))
            return
        if a.n > a.max:
            raise CannotBuild(f'{a.n} is above --max {a.max}; it would need about {a.n**2/1e9:.1f} GB for the matrix '
                              'and several times that to check it. Use --max to allow it, or --explain for the recipe.')
        H = build(a.n, a.offline)
    except CannotBuild as e:
        sys.exit(f'Cannot build: {e}')
    r = check(H)
    ok = r is not None and all(g % M == 0 for g in r)
    if ok:
        word = lambda g: 'all exactly 0' if g == 0 else f'all divisible by {g}'
        print(f'  CHECK PASSED on all {a.n*(a.n-1)//2:,} pairs: rows {word(r[0])}, columns {word(r[1])}')
    else:
        sys.exit(f'  CHECK FAILED: {r}')
    if a.show:
        for row in H:
            print(''.join('+' if x > 0 else '-' for x in row))
    if not a.no_save:
        np.save(f'H_{a.n}.npy', H)
        print(f'  saved H_{a.n}.npy')
    if a.view:
        view(H, Path(f'H_{a.n}.html'))
        print(f'  saved H_{a.n}.html (open it in a browser)')


if __name__ == '__main__':
    main()

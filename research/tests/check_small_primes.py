#!/usr/bin/env python3
"""Check the Frobenius linear algebra and the local test in small-primes.tex."""
from itertools import combinations
from math import prod
from random import Random

from check_sparse_gaps import legendre, rank

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def dot(a, b):
    return (a & b).bit_count() & 1


def pair(a, b):
    # Basis W_i - W_0 (omit the last one). Off-diagonal entries are one.
    return dot(a, b) ^ (a.bit_count() & b.bit_count() & 1)


def apply(cols, x):
    y = 0
    while x:
        i = x & -x
        y ^= cols[i.bit_length()-1]
        x ^= i
    return y


def torsion_matrix(r, bits):
    # Specify <BT_i,T_j> for i<j, including T_{r+1}.
    rows = [0]*(r+1)
    for k, (i, j) in enumerate(combinations(range(r+1), 2)):
        if bits >> k & 1:
            rows[i] |= 1 << j
        else:
            rows[j] |= 1 << i
    for i, t in enumerate(rows):
        if t.bit_count() & 1:
            rows[i] |= 1 << i
    assert apply(rows, (1 << (r+1))-1) == 0
    # Invert the alternating pairing matrix, which is its own inverse.
    mask = (1 << r)-1
    return [(v & mask) ^ (mask if dot(v, mask) else 0) for v in rows[:r]]


def pair_vector(r, i, j):
    def branch(a):
        if not a:
            return 0
        return (1 << (a-1)) if a <= r else (1 << r)-1
    return branch(i) ^ branch(j)


def transvection(r, i, j):
    v = pair_vector(r, i, j)
    return [v*pair(v, 1 << k) for k in range(r)]


def rows_of(cols):
    return [[x >> i & 1 for x in cols] for i in range(len(cols))]


def matrix_product(a, b, mod):
    return [[sum(x*y for x, y in zip(u, v)) % mod for v in zip(*b)] for u in a]


def det_mod(a, mod):
    # Subset expansion along the next unused row, without modular division.
    sums = {0: 1}
    for row in a:
        new = {}
        for used, old in sums.items():
            for i, v in enumerate(row):
                j = 1 << i
                if used & j:
                    continue
                sign = -1 if (used >> i).bit_count() & 1 else 1
                new[used | j] = (new.get(used | j, 0)+sign*old*v) % mod
        sums = new
    return sums[(1 << len(a))-1]


def lift(bits, sign):
    # These are genuine integral transvections for the alternating form
    # with entries 1 above and -1 below the diagonal.
    r = len(bits)
    assert r >= 2
    v = next(x for x in bits if x)
    a = [v >> j & 1 for j in range(r)]
    z = [sum(a[:j])-sum(a[j+1:]) for j in range(r)]
    assert [[x*y % 2 for y in z] for x in a] == rows_of(bits)
    return [[(i == j)+sign*2*x*y for j, y in enumerate(z)] for i, x in enumerate(a)]


def check_orbit(B, x, y, rng):
    bits = 5
    mod = 2 << bits
    a, b = lift(x, 1), lift(y, 1)
    u = matrix_product(matrix_product(a, b, mod),
                       matrix_product(lift(x, -1), lift(y, -1), mod), mod)
    h = [[int(i == j)+2*v+4*rng.randrange(mod//4) for j, v in enumerate(row)]
         for i, row in enumerate(rows_of(B))]
    dets = []
    for _ in range(1 << (bits-1)):
        z = [[(v-(i == j))//2 for j, v in enumerate(row)] for i, row in enumerate(h)]
        assert [[v % 2 for v in row] for row in z] == rows_of(B)
        dets.append(det_mod(z, mod//2))
        h = matrix_product(u, h, mod)
    assert sorted(dets) == list(range(0, 1 << bits, 2))


def finite(g):
    r = 2*g
    rng = Random(1073+g)
    t = r*(r+1)//2
    equations = []
    fibers = {}
    tested = 0
    patterns = range(1 << t) if g <= 2 else (rng.getrandbits(t) for _ in range(4096))
    for bits in patterns:
        B = torsion_matrix(r, bits)
        if rank(B) != r-1:
            continue
        w, = [u for u in range(1, 1 << r) if not apply(B, u)]
        v, = [u for u in range(1, 1 << r) if all(not pair(y, u) for y in B)]
        assert v != w and apply(B, v) == v
        row = (1 << t) | bits
        fibers.setdefault(v, []).append(row)
        equations.append(sum(row << (i*(t+1)) for i in range(r) if v >> i & 1))
        # Test all rank-deficient patterns in genera 1 and 2, sample genus 3.
        if g >= 3 and tested >= 50:
            continue
        for j, k in combinations(range(1, r+2), 2):
            x = transvection(r, 0, j)
            y = transvection(r, 0, k)
            z = apply(x, apply(y, w)) ^ apply(y, apply(x, w))
            if pair(z, v):
                check_orbit(B, x, y, rng)
                tested += 1
                break
        else:
            raise AssertionError("No detecting triple")
    # The nullspace consists of the r classes of independent torsion generators.
    assert r*(t+1)-rank(equations) == r
    if g <= 2:
        assert len(fibers) == (1 << r)-1
        assert all(rank(rows) == t+1-r for rows in fibers.values())
    print(f"Genus {g}: {len(equations)} rows, {tested} determinant orbits, nullity {r}.")


def double(P, roots, p):
    if P is None or P[1] == 0:
        return None
    x, y = P
    m = sum(prod(x-b for b in roots if b != a) for a in roots)*pow(2*y, -1, p) % p
    t = (m*m+sum(roots)-2*x) % p
    return t, (m*(x-t)-y) % p


def local():
    count = curves = 0
    for p in (7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103):
        square_roots = {}
        for y in range(p):
            square_roots.setdefault(y*y % p, []).append(y)
        for t in range(2, p):
            for d in (1, -1):
                e = [0, d % p, t*d % p]
                points = [(x, y) for x in range(p)
                          for y in square_roots.get(prod(x-a for a in e) % p, ())]
                order = len(points)+1
                # A row annihilating the images of every 2-torsion point.
                good = [i for i in e if all(legendre(a-i, p) == 1 for a in e if i != a)]
                assert len(good) == int(order % 8 == 0)
                if not good:
                    continue
                i, = good
                curves += 1
                for P in points:
                    Q = P
                    h = 1
                    while order % (1 << (h+2)) == 0:
                        Q = double(Q, e, p)
                        if Q is None:
                            c = P[0]-i if P[0] != i else prod(i-a for a in e if i != a)
                            assert legendre(c, p) == 1
                            count += 1
                        h += 1
    assert count > 1000
    print(f"Checked {count} local character conditions on {curves} cubic curves.")


if __name__ == "__main__":
    for genus in range(1, 4):
        finite(genus)
    local()

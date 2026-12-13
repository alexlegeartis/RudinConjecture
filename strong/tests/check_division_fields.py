#!/usr/bin/env python3
"""Check the first layer of the division field argument and its lifts."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from random import Random

from check_second_descent import add
from check_small_primes import matrix_product
from check_sparse_gaps import rank
from check_three_gaps import factors

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def xor(values):
    out = 0
    for v in values:
        out ^= v
    return out


def class_ranks(g):
    r = 2*g
    positive = list(range(1, r+2))
    E = list(combinations(range(r+2), 2))
    # Bits 0 and 1 denote -1 and 2. Positive gaps and u labels follow.
    gaps = {e: 4 << j for j, e in enumerate(E)}
    U = {e: b << len(E) for e, b in gaps.items()}
    for table in (gaps, U):
        for i, j in E:
            table[j, i] = table[i, j]
    coeff = {(i, j): gaps[i, j] ^ (i < j)
             ^ xor(gaps[0, k] for k in positive if k not in (i, j))
             for i in positive for j in positive if i != j}
    for i in positive:
        coeff[i, i] = xor(coeff[i, j] for j in positive if j != i)
    T = [[coeff[i, j] for j in positive] for i in positive]
    A = [xor(gaps[0, k] for k in positive if k != j) for j in positive]
    B = [xor(U[0, k] ^ U[j, k] for k in positive if k != j) for j in positive]
    cols = list(coeff.values())
    d = r*(r+1)//2
    assert rank(cols) == d+1
    assert rank(cols+A) == d+1+r
    assert rank(cols+A+B+[2]) == d+1+2*r+1
    assert all(xor(row) == 0 for row in T+[A, B])
    width = 2*len(E)+2
    rows = [sum(w << (i*width) for i, w in enumerate(row)) for row in T+[A, B]]
    assert rank(rows) == r+2 and xor(rows[:-2]) == 0


def lift(g):
    r = 2*g
    # A transvection I+2vv^t J is symplectic in the standard pairing.
    J = [[int(j == i+g)-int(j == i-g) for j in range(r)] for i in range(r)]
    I = [[int(i == j) for j in range(r)] for i in range(r)]
    shifts = [1 << i for i in range(r)]
    shifts += [a | b for a, b in combinations(shifts, 2)]
    layers = [[], []]
    for v in shifts+[0]:
        z = [(v >> i) & 1 for i in range(r)]
        dual = [sum(a*b for a, b in zip(z, col)) for col in zip(*J)]
        if v:
            M = [[I[i][j]+2*z[i]*dual[j] for j in range(r)] for i in range(r)]
            mu = 1
        else:
            M = [[I[i][j]*(5 if i < g else 1) for j in range(r)] for i in range(r)]
            mu = 5
        assert matrix_product(matrix_product(list(zip(*M)), J, 16), M, 16) == [
            [mu*z % 16 for z in row] for row in J]
        for j, h in enumerate((2, 3)):
            if v or j:
                M = matrix_product(M, M, 16)
            a = [M[i][k]-I[i][k] for i in range(r) for k in range(r)]
            assert all(t % (1 << h) == 0 for t in a)
            layers[j].append(sum((t >> h & 1) << k for k, t in enumerate(a)))
    assert layers[0] == layers[1]
    assert rank(layers[0]) == r*(r+1)//2+1
    # Translation components in the successive kernels.
    for h in range(1, 7):
        for v in (0, 1, 7, 17):
            assert ((2+3*(1 << (h+1)))*(1 << (h-1))*v-(1 << h)*v) % (1 << (h+1)) == 0


def square(z):
    return z >= 0 and isqrt(z.numerator*z.denominator)**2 == z.numerator*z.denominator


def actual(xs, ns, q):
    D = prod(ns[1:])
    x = xs[0]
    P = (F(D*q, x*x), F(D*prod(xs), x**4))
    A = (0, D)
    R = add(P, (0, -D), ns)
    e = [sum(prod(sub) for sub in combinations(xs, j)) for j in range(5)]
    s = -F(e[3], e[1])
    t = F(x*x-s, q)
    H = (F(D, t), D*(e[4]+s*e[2]+s*s)/(q*t)**2)
    B = add((0, -D), (H[0], -H[1]), ns)
    assert add(B, B, ns) == R
    for j in (1, 2, 3):
        ej = -D//ns[j]
        assert A[0]-ej == D//ns[j]
        u = 1
        for k in set((1, 2, 3))-{j}:
            for i in (0, j):
                a = (xs[i]+xs[k])//2
                u *= a//gcd(a, q//4)
        assert square((B[0]-ej)*u)
        for k in (1, 2, 3):
            if k != j:
                assert -D//ns[k]-ej == (ns[k]-ns[j])*(D//(ns[j]*ns[k]))


def controls():
    rng = Random(489742)
    for q in (8, 24, 48, 72, 168, 240):
        pool = [x for x in range(1, 2000, 2) if x*x % q == 1]
        for _ in range(100):
            xs = sorted(rng.sample(pool, 4))
            ns = [(x*x-xs[0]**2)//q for x in xs]
            actual(xs, ns, q)
    print("Verified 600 actual halves on the cubic model including their Kummer images.")


def benchmark():
    rng = Random(913146)
    K = 1 << 22
    for s in (4, 6, 8):
        passes = 0
        for _ in range(100):
            xs = sorted(6*(j//2)+(1 if j % 2 == 0 else 5) for j in rng.sample(range(K), s))
            pivots = {-1: 1, 2: 2}
            rows = [1, 2]
            for x, y in combinations(xs, 2):
                U, V = (x+y)//2, (y-x)//2
                d = gcd(U, 6)
                # Take the whole power of each factor of Q=6 that divides U.
                assert V % (6//d) == 0
                for a in (U//d, V//(6//d)):
                    rows.append(xor(pivots.setdefault(p, 1 << len(pivots))
                                    for p, e in factors(a) if e & 1))
            passes += rank(rows) == len(rows)
        print(f"Benchmark at K={K}, s={s}: {passes} of 100 have independent edge classes.")
        assert passes > 0


if __name__ == "__main__":
    for genus in range(1, 13):
        class_ranks(genus)
        if genus <= 6:
            lift(genus)
    controls()
    benchmark()

#!/usr/bin/env python3
"""Check the rank certificates and congruences in quartet-profile.md."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from random import Random

from check_digit import multiples, v2

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def factors(n):
    n = abs(n)
    assert n
    p = 2
    while n > 1:
        if p*p > n:
            yield n
            break
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1


def local(p, a):
    assert a
    if p == -1:
        return int(a < 0)
    v = 0
    while a % p == 0:
        a //= p
        v ^= 1
    if p == 2:
        return v | (a & 6)
    return v | (2 * int(pow(a, (p-1)//2, p) != 1))


def span(vectors):
    group = {0}
    for v in vectors:
        group |= {x ^ v for x in group}
    return group


def certify(ds, extra, good):
    b, c, d = ds
    u, v = b*(d-c), c*(d-b)
    support = [-1, *factors(2*u*v*(v-u))]
    assert len(support) == (6 if d == 13 else 7)
    size = 1 << len(support)
    gens = [(u*v, u), (-u, -u*(v-u)), (b*c, b*d)]

    def global_class(a):
        return sum((local(p, a) & 1) << i for i, p in enumerate(support))

    known = span(global_class(a)*size + global_class(b) for a, b in gens)
    assert len(known) == 8
    classes = [prod(p for j, p in enumerate(support) if w >> j & 1)
               for w in range(size)]
    remaining = set(range(size*size))
    for p in support:
        images = [local(p, r)*8 + local(p, s) for r, s in gens]
        if p == extra[0]:
            x = extra[1]
            assert local(p, x*(x+u)*(x+v)) == 0
            images.append(local(p, x)*8 + local(p, x+u))
        allowed = span(images)
        assert len(allowed) == (2 if p == -1 else 8 if p == 2 else 4)
        l = [local(p, a) for a in classes]
        remaining = {i for i in remaining if l[i//size]*8 + l[i % size] in allowed}
    assert remaining == known
    assert u*v*(v-u) % good
    count = 1 + sum((y*y - x*(x+u)*(x+v)) % good == 0
                    for y in range(good) for x in range(good))
    assert count == (16 if good == 17 else 8)
    sq = []
    for i in (0, b):
        product = abs(prod(x-i for x in (0, *ds) if x != i))
        sq.append(max(j*j for j in range(1, isqrt(product)+1) if product % (j*j) == 0))
    assert sq == [1, 4] and b > max(sq)
    print(f"{ds} leaves 8 of {size*size} Kummer classes. Good reduction order {count}.")


def mod16(x):
    x = Fraction(x)
    return x.numerator * pow(x.denominator, -1, 16) % 16


def scaled_log(x, j):
    s, r = divmod(x - 1, 1 << j)
    assert not r
    return (s - (1 << (j - 1))*s*s) % 16


def odd_correction(ds):
    shifts = (0, *ds)
    diff = [abs(j-i) for i, j in combinations(shifts, 2)]
    delta = 0
    for p in factors(prod(diff)):
        if p == 2:
            continue
        pairs = [d for d in diff if d % p == 0]
        if len(pairs) != 2:
            continue
        a, b = [sum(d % p**k == 0 for k in range(1, d.bit_length())) for d in pairs]
        # Only use unequal valuation at 3 and then test actual steps divisible by 3.
        eta = Fraction(2*a*b, a+b)
        if (a != b and p != 3) or eta.denominator % 2 == 0:
            return None
        delta += eta*scaled_log(p*p, 3)
    return mod16(delta)


def parameters(ds):
    b, c, d = ds
    s, a, delta = b+c+d, b*c+c*d+d*b, b*c*d
    u = 4*a - s*s
    v = s*u - 8*delta
    if not u or not v:
        return None
    gamma = v2(u)
    e = 3 + v2(v) - 2*gamma
    if e < 3 or gamma > 2 + v2(delta):
        return None
    correction = odd_correction(ds)
    if correction is None:
        return None
    g = -u**3 + 32*delta*v
    k = (scaled_log((u >> gamma)**2, 3) - correction) % 16
    f = (scaled_log(((u*g) >> (4*gamma))**2, 4) - 2*correction) % 16
    t = Fraction(-8*v, u*u)
    l = mod16(t*(1 - s*t/4)/(1 << e))
    return e, k, f, l


def rule(ds, param, z):
    e, k, f, l = param
    h = (1 - (1 << (e - 2))*sum(ds)*z)*pow(l, -1, 16)
    return -h*(k - f + f*h*z) % 16


def example():
    x, y = (5, 6, 13), (5, 13, 22)
    certify(x, (7, 3), 17)
    certify(y, (11, 1), 7)
    assert parameters(x) == (3, 5, 0, 13)
    assert parameters(y) == (3, 13, 8, 1)
    for z in range(16):
        assert rule(x, parameters(x), z) % 8 == 7
        assert rule(y, parameters(y), z) % 8 == 3


def check_multiples():
    rng = Random(5463)
    tested = balanced = corrected = 0
    for _ in range(320):
        ds = rng.sample(range(1, 46), 3)
        if gcd(*ds) != 1:
            continue
        if sum(d % 2 for d in ds) == 1:
            j, = [d for d in ds if d % 2]
            ds = [x-j for x in (0, *ds) if x != j]
        par = parameters(ds)
        if not par:
            continue
        e = par[0]
        for m, t in multiples(ds, 17):
            if m == 1 or t.numerator % 3:
                continue
            q, a = t.numerator, t.denominator
            assert all(isqrt(a+q*x)**2 == a+q*x for x in (0, *ds))
            assert v2(q) == e + v2(m*m-1) - 3
            j = v2(q) - e
            assert (a-1) % (8 << j) == 0
            lhs = -scaled_log(a, 3+j)*pow(q >> (e+j), -1, 16)*a
            z = mod16(t/(1 << e))
            assert lhs % 16 == rule(ds, par, z)
            tested += 1
            balanced += sum(i % 2 for i in ds) == 2
            corrected += bool(odd_correction(ds))
    assert tested >= 500 and balanced > 200 and corrected > 80
    print(f"Compared {tested} exact multiples including {balanced} balanced cases "
          f"and {corrected} nontrivial corrections.")


if __name__ == "__main__":
    example()
    check_multiples()

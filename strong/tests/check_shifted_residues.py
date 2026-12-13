"""Finite checks for notes/shifted-residues.tex. No asymptotic cutoff."""
from collections import defaultdict
from cmath import exp
from fractions import Fraction as F
from math import gcd, isqrt, pi, sin, sqrt
from random import Random


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def symbol(value, p):
    s = pow(value, (p - 1) // 2, p)
    return s if s <= 1 else s - p


def check_exponents():
    # Worst case at an endpoint by convexity. Check exact coverage.
    for beta, sections in [
        (F(1), [(F(2, 3), F(10, 7), 1, F(4, 7)), (F(10, 7), F(2), 2, F(4, 7))]),
        (F(1, 2), [(F(2, 3), F(1), 2, F(1, 6)),
                   (F(1), F(26, 15), 3, F(4, 15)),
                   (F(26, 15), F(2), 4, F(4, 15))])
    ]:
        last = F(2, 3)
        for left, right, j, expected in sections:
            assert last == left < right
            worst = max((max(u, j * beta) - F(1, 2) - u / 4) / j for u in (left, right))
            assert worst == expected
            last = right
        assert last == 2

    assert F(9, 20) + F(1, 40) + F(3, 8) + F(1, 100) == F(86, 100)
    assert F(86, 100) < F(9, 10)
    assert (1 - (F(22, 7) * F(2, 5))**2 / 6)**2 > F(1, 2)


def root_count(b):
    ans = 1
    for p in primes_upto(isqrt(b)):
        k = 0
        while b % p == 0:
            b //= p
            k += 1
        if k:
            ans *= 2 if p != 2 else 1 << min(k - 1, 2)
    if b > 2:
        ans *= 2
    return ans


def check_containment():
    ratios = []
    for b in range(1, 1001):
        rho = sum((x*x - 1) % b == 0 for x in range(b))
        assert rho == root_count(b)
        ratios.append((F(rho * rho, b), b))
    assert max(ratios) == (F(8, 3), 24)
    assert sum(r[0] == F(8, 3) for r in ratios) == 1
    benchmark = [(v*v - 1) // 24 for v in range(1, 6000) if gcd(v, 6) == 1]
    gaps = [b - a for a, b in zip(benchmark, benchmark[1:])]
    assert all(g == (j // 2 + 1 if j % 2 else j + 1) for j, g in enumerate(gaps))
    for k in range(2, 301):
        assert min(y - x for x, y in zip(benchmark, benchmark[k-1:])) == benchmark[k-1]
    lookup = set(benchmark)
    for j in range(1, 540):
        if gcd(j, 6) == 1:
            assert all((j*j - 1) // 24 + j*j*b in lookup for b in (0, 1, 2, 5))


def check_shifts(primes):
    # Take signed classes of all linear forms in a translated or
    # reflected quadratic set. Check the two cases at the same prime.
    rng = Random(5019)
    m = 38
    cases = aligned = different = 0
    values = range(-m, m + 1)
    small = primes_upto(100)
    for i in range(90):
        a = rng.randrange(1, 100)
        q = rng.choice([1, -1, 2, 7, 11, -7, 24, 37])
        ns = [n for n in values if 0 <= a + q*n == isqrt(max(0, a + q*n))**2]
        if not ns:
            continue
        for c, b in [(a, q), (1, 24), (0, 1), (-1, 3), (-103, 1),
                     (rng.randrange(-1000, 1000), rng.randrange(1, 200))]:
            if b <= 0 or gcd(c, b) != 1:
                continue
            classes = defaultdict(list)
            for n in ns:
                t = c + b*n
                if t == 0:
                    continue
                d, w = t, 1
                for l in small:
                    while d % (l*l) == 0:
                        d //= l*l
                        w *= l
                assert d*w*w == t and gcd(b, d*w) == 1
                classes[d].append((n, w))
            for d, group in classes.items():
                residues = set(w % b for n, w in group)
                assert len(residues) <= root_count(b)
                for p in primes:
                    if b*d*q % p == 0:
                        continue
                    s = (-a * pow(q, -1, p)) % p
                    for n, w in group:
                        cases += 1
                        assert symbol(n-s, p) in (0, symbol(q, p))
                        if (c + b*s) % p == 0:
                            if w % p:
                                aligned += 1
                                assert symbol(d, p) == symbol(q*b, p)
                            continue
                        different += 1
                        r, j = w % b, w // b
                        chars = [symbol((d*(r+b*t)**2-c-b*s)*b, p) for t in range(p)]
                        assert chars[j % p] == symbol(n-s, p)
                        assert abs(sum(chars)) == 1 and chars.count(0) <= 2
                        good = sum(val in (0, symbol(q, p)) for val in chars)
                        assert 2*good <= p+3
    assert min(aligned, different) > 100
    return cases


def e(x):
    return exp(2j*pi*x)


def check_fourier(primes):
    rng = Random(5098764)
    cases = 0
    gauss = {p: sum(symbol(t, p)*e(t/p) for t in range(p))/sqrt(p) for p in primes}
    for p in primes:
        assert abs(abs(gauss[p]) - 1) < 1e-12
        for r in primes:
            if p == r:
                continue
            m = p*r
            kappa = gauss[p]*gauss[r]*(-1)**((p-1)*(r-1)//4)
            for s, t in [(rng.randrange(p), rng.randrange(r)),
                         (-pow(24, -1, p) % p, -pow(24, -1, r) % r)]:
                u = (s + p * (t - s) * pow(p, -1, r)) % m
                assert u % p == s and u % r == t
                z = [symbol(n-s, p)*symbol(n-t, r) for n in range(m)]
                for h in (0, 1, -2, 3, p, r):
                    exact = sum(val*e((h*n % m)/m) for n, val in enumerate(z))
                    approx = sqrt(m)*kappa*symbol(h, p)*symbol(h, r)*e((h*u % m)/m)
                    assert abs(exact - approx) < 1e-10
                # Periodize sinc squared exactly via the cosecant identity.
                # L is an integer, so residues modulo mL preserve the numerator.
                for L in (4, 9):
                    direct = 1.0*z[0]
                    for n in range(1, m*L):
                        if n % L:
                            direct += z[n % m]*(sin(pi*(n % L)/L)/sin(pi*n/(m*L))/m)**2
                    pred = L*kappa/sqrt(m)*sum(
                        (1 - abs(h)*L/m)*symbol(h, p)*symbol(h, r)*e((h*u % m)/m)
                        for h in range(-m//L, m//L+1) if 0 < abs(h)*L < m)
                    assert abs(direct-pred) < 1e-9
                    cases += 1
    return cases


if __name__ == "__main__":
    check_exponents()
    check_containment()
    ps = primes_upto(47)[2:]
    print("shifted residues:", check_shifts(ps), "local checks,",
          check_fourier(ps[:10]), "Fourier comparisons")

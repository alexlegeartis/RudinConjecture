#!/usr/bin/env python3
"""Exact scalar checks for strong-rudin.tex and rudin-parity.tex.

Only Python's standard library is needed. Run with python3 check_step.py.
There is no enumeration of sets of square indices or of progression lengths.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Please run with assertions enabled.")

# Logs are bounded above and below by integers in units of 1 / D.
D = 10**10

def series(u, v):
    # 2 atanh(u/v), with 0 <= u/v <= 1/3. Truncation error < 3 / 3**41.
    assert 0 <= 3 * u <= v
    z = Fraction(u, v)
    return 2 * sum(z**j / j for j in range(1, 41, 2))

LN2 = series(1, 3)

@lru_cache(None)
def lo(a, b=1):
    assert 1 <= b <= a <= 2**32
    e = (a // b).bit_length() - 1
    t = b << e
    return int(D * (e * LN2 + series(a - t, a + t)))

def hi(a, b=1):
    # Total series error <= 33 * 3 / 3**41 < 1 / D.
    return lo(a, b) + 2

primes = [i for i in range(2, 2400)
          if all(i % j for j in range(2, isqrt(i) + 1))]
L, S = [0], [0]
for p in primes:
    L.append(L[-1] + lo(p))
    S.append(S[-1] + lo(p)**2)
assert len(primes) >= 315

def small_periods():
    # If 2**s<K, the two necessary inequalities for Q leave only these Q.
    possible = []
    for Q in range(1, 385):
        s = sum(Q % p == 0 for p in primes if p <= Q)
        R = 2**s
        if s <= 4 and 2*Q < 3*R*R and 8*Q*(22-R)**2 < 3*(22*R)**2:
            possible.append(Q)
    assert possible == [6, 30, 42, 210, 330]
    for Q in possible[1:]:
        q, period = 4 * Q, 2 * Q
        groups = defaultdict(list)
        for x in range(period):
            if gcd(q, x) == 1:
                groups[x*x % q].append(x)
        for roots in groups.values():
            R = len(roots)
            v = roots + [r + period for r in roots]
            E = max((1+j)*period - R*(v[i+j] - v[i])
                    for i in range(R) for j in range(R))
            assert 22*period > E
            assert 8*Q*(22*period - E)**2 > 3*(22*R*period)**2

def test(K, s):
    # Upper bound for W under the centered Gram inequality.
    B = hi(3*K*K, 4)
    U = isqrt(((K-1)*B)**2 * s // (K*(K-1-s))) + 1
    if L[s] > U:
        return 'primorial'
    # Minimize the quadratic form over relaxed coordinate bounds.
    for n in range(s):
        t = K-1-n
        if t * lo(primes[n]) >= L[s] - L[n]:
            if K*(t*(S[s]-S[n]) - (L[s]-L[n])**2) > t*(K-1)*B**2:
                return 'Gram'
            break
    # Two covering arguments for the two possible initial root ranges.
    for flip, A in [(0, hi(3*K*K, 16)), (1, hi(27*K*K, 16))]:
        for h in range(1, s+1):
            boxes = 2**(h-flip)
            if boxes >= K:
                break
            k = (K+boxes-1)//boxes
            P = L[s] - L[s-h]
            d = k*k - k%2
            v = 2*k*hi(k) - 4*(k-1)**2*lo(2)
            rhs = k*(k-1)*A + v
            if (d*P - (k-k%2)*U > rhs or
                (h*d - (k-k%2)*s)*P > h*rhs and h*d > (k-k%2)*s):
                break
        else:
            raise AssertionError((K,s,flip))
        assert boxes < K, (K,s,flip)
    return 'projection'

def endpoint_checks():
    # Initial comparisons and growth factors for the two theorems.
    K = 22
    X = Fraction(3*K*K, 8)
    P = prod(primes[:K-4])
    assert P == 117288381359406970983270
    assert P > X**10 and P > 12**21 and P > (2*X)**9
    assert Fraction(K+1,K)**20 < 3
    assert primes[K-4] == 67 and prod(primes[:20]) >= 20**20
    # Theorem 1. Clear all fractional powers in the endpoint comparisons.
    c = Fraction(31,100)**2
    C = Fraction(99,1000)
    assert Fraction(31,100)**(K*(K-1))*2**(2*(K-1)**2)>K**K
    assert 20 < 12*c*X and c + 5/(12*X) < C
    assert 4*P > (4*X)**5
    assert 4*P > (4*X)**3 * 5917**4
    assert P**16 > (C*X**2)**105
    assert P**18 > (203**4*(C*X**2)**3)**21
    # Theorem 2. Growth of the primorial versus the upper bound for H.
    for k,r in [(22,5), (45,11), (61,15)]:
        x = Fraction(3*k*k,8)
        p = prod(primes[:k-4])
        assert p**(k-1-r) > (C*x*x)**(r*(k-1))
    assert Fraction(46,45)**60 < 4 and 67**3>4**4

    # Numerical height and short-interval reductions in strong-rudin.tex.
    assert P > 10**16 * X**3
    # Clear the exponents in D_22 and in the primorial ratios.
    e = K*(K-1)
    assert X**e * K**K < 56**e * 2**(2*(K-1)**2)
    assert P**16 > 3250**105 and P > 40000**5
    assert Fraction(56**2,3250) + Fraction(4*X,40000) < 1
    assert 67**16 > Fraction(23,22)**420

def main():
    endpoint_checks()
    small_periods()
    counts = Counter()
    for K in range(22, 320):
        for s in range((K-1).bit_length(), K-4):
            counts[test(K,s)] += 1
    assert counts == {'projection': 1851, 'Gram': 347, 'primorial': 45133}
    print('All scalar checks passed.', dict(counts))

if __name__ == '__main__':
    main()

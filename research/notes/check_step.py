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

primes = [i for i in range(2, 100000)
          if all(i % j for j in range(2, isqrt(i) + 1))]
L, S = [0], [0]
for p in primes:
    L.append(L[-1] + lo(p))
    S.append(S[-1] + lo(p)**2)
LIMIT = 2 * 9 * 2**9
assert len(primes) >= LIMIT
lower_sq = [value**2 for value in L]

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
    # Minimize (K-1-s)z^2 + sum_i (L_i-z)_+^2 in scaled units.
    # With n inactive terms, (K-1-n)z = sum_{i>n} L_i.
    for n in range(s):
        t = K-1-n
        if t * lo(primes[n]) >= L[s] - L[n]:
            if K*(t*(S[s]-S[n]) - (L[s]-L[n])**2) > t*(K-1)*B**2:
                return 'Gram'
            break
    # Average the projections agreeing on h and h+1 coordinates.
    # Both have the same number of boxes. P2 bounds twice the mean weight.
    for h in range(1, s):
        boxes = 2**h
        if boxes >= K:
            break
        k = (K+boxes-1)//boxes
        P2 = 2*L[s] - L[s-h] - L[s-h-1]
        d, m = k*k - k%2, k - k%2
        rhs = k*(k-1)*B + 2*k*hi(k) - 4*(k-1)**2*lo(2)
        # M <= U and M <= 2sP/(2h+1). Ignore the second bound
        # when it gives a nonpositive coefficient on P.
        if d*P2 - 2*m*U > 2*rhs:
            return 'projection'
        f = (2*h+1)*d - 2*m*s
        if f > 0 and f*P2 > 2*(2*h+1)*rhs:
            return 'projection'
    raise AssertionError((K,s))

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
    # log(3(4(h+1)2^h)^2/4)/(h+1/2) is decreasing from h=9.
    assert 20*(18*hi(2)+2*hi(10)+hi(12)) < 21*19*D
    assert 10*3*9*lo(9) > 21*19*D
    assert 9*lo(13) > 21*D and 10*lo(9) > 21*D
    assert 10*(D + hi(LIMIT)) < LIMIT*lo(4, 3)
    # p_1 ... p_s >= s^s from s = 13 on. The remaining induction
    # through 19 is checked here, then use p_{s+1} >= 3s-2.
    for s in range(13, 21):
        assert prod(primes[:s]) >= s**s
    for K in range(22, LIMIT):
        B = hi(3*K*K, 4)
        rhs = ((K-1)*B)**2
        passed = 0
        for s in range((K-1).bit_length(), K-4):
            # Test the primorial inequality without a square root.
            if lower_sq[s] * K * (K-1-s) > rhs*s:
                passed += 1
            else:
                counts[test(K,s)] += 1
        counts["primorial"] += passed
    assert sum(counts.values()) == sum(K-4-(K-1).bit_length() for K in range(22, LIMIT))
    assert counts == {'projection': 99334, 'Gram': 12463, 'primorial': 42201363}
    print('All scalar checks passed.', dict(counts))

if __name__ == '__main__':
    main()

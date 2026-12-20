#!/usr/bin/env python3
"""Exact scalar checks for strong-rudin.tex and rudin-parity.tex.

Only Python's standard library is needed. Run with python3 check_step.py.
There is no enumeration of sets of square indices or of progression lengths.
"""
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod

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

primes = [i for i in range(2, 400)
          if all(i % j for j in range(2, isqrt(i) + 1))]
L = [0]
for p in primes:
    L.append(L[-1] + lo(p))

def last_roots():
    # For r <= 3, n_r >= r suffices. The bound at r = 0 is trivial.
    assert all(24*r >= (3*r-1)**2 for r in (1,2,3))
    # For s <= 4 the final 17 roots contain at least 1 + 16 / 2^s
    # in one residue class. Q is even and different from 6.
    assert min(Fraction(q,4**s) for s,q in enumerate([2,10,30,210],1)) == Fraction(15,32)
    assert Fraction(3,8)*Fraction(17,16)**2 < Fraction(15,32)

def C_squared(k):
    return Fraction(3,8) * (8*k-7)**2 * Fraction(k+1,2*k)**2

def sign_bounds():
    # Three columns, eight patterns. For s=5,6,7 use (12-s)L_3 > 18 log C_3.
    for s in (5,6,7):
        assert prod(primes[s-3:s])**(12-s) > C_squared(3)**9
    # For s >= 8 take the largest odd k <= s. Then k >= 7, z=3s-9 >= 15.
    assert (15-2)*(15+4) > 15**2 and 15*lo(15) > 40*D
    assert 6*Fraction(57,56)**2 < Fraction(25,4)
    assert 3*8-4 == Fraction(5,2)*8

    # At each endpoint, use a lower bound for X and an upper bound for D(K).
    # All logs are scaled by D. Concavity in 1/K handles the interval.
    def check(s, m, x, a, b, margin):
        assert 0 < x and 1 <= m <= s < a-1 and a <= b
        for K in (a,b):
            lhs = x*x*(Fraction(1,m)-Fraction(1,K-1-s+m))
            rhs = Fraction(K-1,K)*hi(3*K*K,4)**2
            assert lhs-rhs > margin*D**2, (K,s,m)

    for s in range(8,18):
        def A(k):
            c = C_squared(k)
            return (k+1)*(L[s]-L[s-3]) - k*hi(c.numerator,c.denominator)
        if s <= 10:
            check(s, s, A(3), 22, 32, 1)
        else:
            check(s, 8, L[s]-L[s-8], 22, 32, 2)
        check(s, s, A(5), 33, 8*(s-1), 8)
    print('Three columns: s=5,6,7 and 20 intervals passed. Margins exceed 1, 2, 8 by row.')

def endpoint_checks():
    # Additional endpoint comparisons for the archived notes.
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

    # Numerical height and short-interval reductions in notes/strong-rudin.tex.
    assert P > 10**16 * X**3
    # Clear the exponents in D_22 and in the primorial ratios.
    e = K*(K-1)
    assert X**e * K**K < 56**e * 2**(2*(K-1)**2)
    assert P**16 > 3250**105 and P > 40000**5
    assert Fraction(56**2,3250) + Fraction(4*X,40000) < 1
    assert 67**16 > Fraction(23,22)**420

def main():
    endpoint_checks()
    last_roots()
    sign_bounds()
    print('All scalar checks passed.')

if __name__ == '__main__':
    main()

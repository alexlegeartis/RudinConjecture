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
LIMIT = 250

def small_periods():
    # The four possible values of s leave just two exceptional periods.
    assert 2*prod(primes[:5]) > 3*4**5
    possible = []
    for Q in range(2,384,2):
        if Q==6:
            continue
        R=2**sum(Q%p==0 for p in primes if p<=Q)
        m=R if Q%4==0 else R//2
        if R<=16 and 2*Q<3*R**2 and 8*Q*(22-m)**2<3*R**2*22**2:
            possible.append(Q)
    assert possible == [30,210]
    assert (8*25)**2*315 < (25-8)**2*210**2 and 430**2>24**2*315
    for square,roots in [(1,[1,11,19,29]),(49,[7,13,17,23])]:
        assert [x for x in range(30) if x*x%120==square] == roots
        cycle = roots + [30+x for x in roots]
        for i in range(4):
            for j in range(1,5):
                assert 2*(cycle[i+j-1]-cycle[i]) >= 15*j-28
    assert (15*22-28)**2 > 4*22**2*45

def sign_bounds():
    # Use k=3 roots from the final 17 or 33. The span bound
    # depends only on this number and the common difference.
    tail = projection = 0
    for a,b,h in [(22,32,3),(33,249,4)]:
        hits = 2**(h+1)+1
        assert hits <= a and 2**(h+1) < a
        rhs = 3*hi((3*hits-1)**2,54)
        for s in range(h+2,18):
            def upper(m):
                def at(K):
                    d = K-1-s
                    return isqrt(hi(3*K*K,4)**2*m*(d+m)//d)+1
                return max(at(a),at(b))
            if h==3 and s>=11:
                assert L[s]-L[s-8] > upper(8)
                tail += 1
            else:
                bound = L[s]-L[s-h]
                assert 4*bound-min(upper(s),Fraction(s*bound,h)) > rhs
                projection += 1
    assert (tail,projection) == (7,18)
    print('Sign bounds: 7 variance and 18 agreement comparisons passed.')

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
    small_periods()
    sign_bounds()
    # Endpoint comparisons in the argument for all K >= 250.
    assert 2*(hi(12)+2*hi(4)+10*hi(2)) < 25*D
    assert 10*(5*4+1) <= LIMIT
    assert 10*(6*5+1) <= 8*2**6
    assert 72*lo(20)**2 > 625*D**2
    # Compare the actual endpoints for h=5,6 and the slopes from h=7.
    for h in (5,6):
        right = hi(3*(h-1)**2,8)+2*h*hi(2)
        for s in (h+3,h*(h-1)-1):
            assert (2*h*h-2*h-s)*lo(s) > (2*h-3)*right
    assert 5*(hi(3*36,8)+14*hi(2)) < 9*7*D
    assert 5*(2*hi(2)+Fraction(2,6)*D) < 9*D
    assert lo(8)>2*D and 5*lo(41)>18*D
    for s in range(8,13):
        assert prod(primes[2:s]) >= s**(s-2)
    assert 10*(D + hi(LIMIT)) < LIMIT*lo(4, 3)
    # p_1 ... p_s >= s^s from s = 13 on. The remaining induction
    # through 19 is checked here, then use p_{s+1} >= 3s-2.
    for s in range(13, 21):
        assert prod(primes[:s]) >= s**s
    print('All scalar checks passed.')

if __name__ == '__main__':
    main()

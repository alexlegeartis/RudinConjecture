#!/usr/bin/env python3
"""Check scalar estimates for primitive lists, weighted signs and prime counts."""

from fractions import Fraction as F
from math import isqrt, prod

from check_window import lower, upper, threshold, PRIMES, determinant

if not __debug__:
    raise SystemExit("Run this verifier with assertions enabled.")


def primes_up_to(n):
    sieve = bytearray(n+1)
    for i in range(2, isqrt(n)+1):
        if not sieve[i]:
            sieve[i*i::i] = bytes([1])*((n-i*i)//i+1)
    return [i for i in range(2, n+1) if not sieve[i]]


def product(values):
    if len(values) <= 64:
        return prod(values)
    i = len(values)//2
    return product(values[:i])*product(values[i:])


def loss(k, y):
    # Upper bound on the height loss after moving the term linear
    # in the mean height X to the left.
    slope = F(3, 32) - F(3, 8)*upper(12)/(y*lower(2))
    t = upper(k)
    const = 2045 if y == 18 else 11642
    overlap = ((F(7, 20)*t + F(1, 8))*k + const)/(k-5)
    gaps = F(402, 100)+5*t/lower(41)
    cost = F(53, 12)*t + upper(2)/2 + upper(12)*(F(3, 8)*overlap + gaps)
    return slope, cost


def sqrt_above(x):
    a = F(x)
    return F(isqrt(a.numerator * 10**12 // a.denominator) + 1, 10**6)


def prime_sums(ps):
    # Integrate the weight of the prime powers omitted by a threshold.
    # Also integrate sqrt(psi) using its constant values between jumps.
    y = 7000
    total = 0
    jumps = []
    for p in ps:
        if p > y:
            break
        x = p
        largest = 0
        while x <= y:
            largest = max(largest, upper(x)*upper(y, x))
            jumps.append((x, upper(p)))
            x *= p
        total += largest
    assert total < 6840
    value = area = 0
    prev = 1
    for x, jump in sorted(jumps) + [(y, 0)]:
        area += sqrt_above(value)*upper(x, prev)
        value += jump
        prev = x
    assert area < 164


def weighted_step(k, H):
    # H is a lower bound for log(Q) + Lambda.
    d = 9
    delta = k * upper(3*k*k, 4)/H
    mass = ((k-d-2)*lower(7000) - 6840*k/H
            - 164*delta*sqrt_above(k/H) - delta**2*upper(7000))
    det = (2*mass + F(2*(k-d-1), d)*lower(2)
           - F(k, d)*upper(k) - (d+1)*upper(3*k*k, 8))
    return F(k-1, k) * det


def weighted_checks(ps):
    prime_sums(ps)
    # The unweighted determinant alone suffices starting at 770.
    assert 6296 + 270*F(23, 2) > 7220 + 8*270
    assert upper(4) < F(7, 5)
    for k in range(500, 770):
        bound = 6296 + F(23, 2)*(k-500)
        for _ in range(3):
            bound = weighted_step(k, bound - F(7, 5))
        assert bound > 7220 + 8*(k-500)
    assert 15992*lower(2) > 7220 > 3135*upper(10)+upper(4)
    # The degree-eight reduction with constant 10.
    v = 10*upper(3*500**2, 2*(500-5))-F(79, 10)
    assert 2*lower(38416)-upper(189) > F(158, 10)
    assert 28*(F(201*8, 7)+F(33, 70)*v+upper(2)/2) < 7220
    assert F(132, 500) < 8


def verify():
    ps = primes_up_to(2**21)
    assert ps[:len(PRIMES)] == PRIMES
    PRIMES.extend(ps[len(PRIMES):500])
    for y, count, bound in [(18, 23000, 2045), (21, 155611, 11642)]:
        primes = [p for p in ps if p <= 2**y]
        assert len(primes) == count
        log_floor = product(primes).bit_length()-1
        assert count - F(log_floor, y) < bound
    assert sum(1-lower(p)/upper(41) for p in ps if p <= 41) < F(402, 100)

    # Proper spans and bounds for the mean Vandermonde.
    assert F(9*21, 38416**2)*F(15*53, 8*48)**20 < 1
    assert F(1, 5)+F(1, 7) < F(7, 20) and lower(6) > 1
    for m in range(2, 6):
        assert (min(m-1, 3) - F(1, 5))**2 < F(8*(m-1), 3)
    assert F(3, 8) < F(5, 8)**2

    # Height interval and the 21-hit prefix search.
    assert 2*16000+6*(156).bit_length()+4 == 32052
    assert 21*16000//20+6*(6000).bit_length()+8 == 16886
    assert (3*32052+112)*256 < 2**31
    assert 4*16886*192*40000 < 2**63
    assert 195 < 2**8 and sum(2*195-i for i in range(1, 196)) == 56940
    for k in range(22, 500):
        assert threshold(k) <= 195*(k-20)
    determinant(500, 6296)
    weighted_checks(ps)
    assert 52 == sum(1 for n in range(1, isqrt(1+24*1001)+1) if n%2 and n%3)
    assert threshold(52) == 1001
    assert 132*upper(500)+5216 < 6296 and F(132, 500) < F(23, 2)
    assert 28*F(8, 7)*(1 + 2*9**2) == 5216

    # Cases too short to apply the asymptotic determinant.
    for k in range(53, 500):
        slope, cost = loss(k, 18)
        assert 7996*lower(2)*slope > cost + 10
    # Long case and derivatives of both sides for real k >= 500.
    slope, cost = loss(500, 21)
    assert 3148*slope > cost+10
    rate = F(53, 12)+upper(12)*(F(3, 8)*F(7, 20)*F(500, 495)+5/lower(41))
    assert rate < 9 and F(9, 500) < slope*F(23, 4)
    assert 15992*lower(2) > 6296 > 2733*upper(10)+upper(4)
    print("Verified the prime counts, prefixes, weighted determinant, "
          "10^3135 step comparison and bounds on the abc defects.")


if __name__ == "__main__":
    verify()

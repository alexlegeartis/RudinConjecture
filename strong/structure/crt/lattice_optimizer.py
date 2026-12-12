#!/usr/bin/env python3
"""Exact positive-lattice minimization for primitive square-root offset shapes.

For c == s*h (mod G), c,h >= 1, minimize c+H*h.
Uses Euclidean floor sums and binary search; no enumeration up to H or G.
"""
from functools import reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import time


def floor_sum(n, m, a, b):
    """sum((a*i+b)//m for i in range(n)), n>=0,m>=1; signed a,b allowed."""
    if n < 0 or m < 1:
        raise ValueError('floor_sum requires n>=0 and m>=1')
    qa, a = divmod(a, m)
    qb, b = divmod(b, m)
    ans = qa*n*(n-1)//2 + qb*n
    while True:
        if a >= m:
            qa, a = divmod(a, m)
            ans += qa*n*(n-1)//2
        if b >= m:
            qb, b = divmod(b, m)
            ans += qb*n
        y = a*n+b
        if y < m:
            return ans
        n, b = divmod(y, m)
        m, a = a, m


def triangle_count(M, H, G, s, max_h=None):
    """Count positive lattice points with c+H*h <= M, optionally h<=max_h."""
    if M <= H:
        return 0
    k = (M-1)//H
    if max_h is not None:
        k = min(k, max_h)
    if k <= 0:
        return 0
    return (floor_sum(k, G, -(H+s), M-(H+s))
            - floor_sum(k, G, -s, -s))


def minimize_positive_lattice(H, G, s):
    if H < 1 or G < 1:
        raise ValueError('H and G must be positive')
    s %= G
    low, high = H+1, H+(s if s else G)
    calls = 0
    while low < high:
        mid = (low+high)//2
        count = triangle_count(mid, H, G, s)
        calls += 1
        if count:
            high = mid
        else:
            low = mid+1
    M = low
    low, high = 1, (M-1)//H
    while low < high:
        mid = (low+high)//2
        count = triangle_count(M, H, G, s, mid)
        calls += 1
        if count:
            high = mid
        else:
            low = mid+1
    h = low
    c = ((s*h-1) % G)+1
    assert c+H*h == M
    assert c >= 1 and h >= 1 and (c-s*h) % G == 0
    assert triangle_count(M-1, H, G, s) == 0
    return {'c': c, 'h': h, 'objective': M, 'count_calls': calls,
            'optimal_point_count': triangle_count(M, H, G, s)}


def xgcd(a, b):
    old_r, r, old_s, ss, old_t, tt = a, b, 1, 0, 0, 1
    while r:
        q = old_r//r
        old_r, r = r, old_r-q*r
        old_s, ss = ss, old_s-q*ss
        old_t, tt = tt, old_t-q*tt
    return old_r, old_s, old_t


def shape_invariant(offsets):
    ds = sorted(set(offsets))
    if len(ds) < 3:
        raise ValueError('The cubic-gcd invariant requires at least three distinct offsets')
    ds = [d-ds[0] for d in ds]
    content = reduce(gcd, ds)
    ds = [d//content for d in ds]
    G = reduce(gcd, [abs(a*b*(a-b)) for a, b in combinations(ds[1:], 2)])
    g, weighted = 0, 0
    for d in ds[1:]:
        new_g, a, b = xgcd(g, d)
        weighted = a*weighted+b*d*d
        g = new_g
    assert g == 1
    s = -weighted % G
    assert all(d*(d+s) % G == 0 for d in ds)
    return ds, G, s


def optimize_shape(offsets):
    ds, G, s = shape_invariant(offsets)
    H = ds[-1]
    result = minimize_positive_lattice(H, G, s)
    c, h, M = result['c'], result['h'], result['objective']
    assert H*M % G == 0
    indices = [d*(c+h*d)//G for d in ds]
    assert all(d*(c+h*d) % G == 0 for d in ds)
    roots = [c+2*h*d for d in ds]
    q = 4*h*G
    assert all(x*x == roots[0]*roots[0]+q*n for x, n in zip(roots, indices))
    result.update({'offsets': ds, 'H': H, 'G': G, 's': s,
                   'Phi': H*M//G, 'N': 1+H*M//G, 'indices': indices,
                   'roots': roots, 'q': q})
    return result


def verify_small_cases():
    floor_checks = 0
    for n in range(9):
        for m in range(1, 10):
            for a in range(-10, 11):
                for b in range(-10, 11):
                    assert floor_sum(n, m, a, b) == sum((a*i+b)//m for i in range(n))
                    floor_checks += 1
    optimum_checks = 0
    for G in range(1, 61):
        for H in range(1, 11):
            for s in range(G):
                got = minimize_positive_lattice(H, G, s)
                exact = min((H*h+((s*h-1) % G)+1, h) for h in range(1, G+1))
                assert (got['objective'], got['h']) == exact
                optimum_checks += 1
    return {'floor_sum_exact_checks': floor_checks,
            'lattice_bruteforce_checks': optimum_checks,
            'bruteforce_scope': '1<=G<=60; 1<=H<=10; every s in [0,G); h in [1,G].'}


def main():
    start = time.perf_counter()
    checks = verify_small_cases()
    original = optimize_shape([0, 14, 65, 170])
    family = []
    for t in [0, 1, 2, 3, 10, 100, 1000, 10**6, 10**12]:
        r = 1378+3094*t
        u, v, w = 2*r+3, r+5, 5*r-1
        result = optimize_shape([0, 7*u*v, 13*v*w, 17*u*w])
        result['t'] = t
        result['one_known_realization_N'] = 304+680*t
        family.append(result)
    output = {'algorithm': 'Exact O(log^2 G) positive-triangle floor-sum optimization.',
              'checks': checks, 'original_shape': original, 'four_root_family': family,
              'wall_seconds': time.perf_counter()-start}
    Path(__file__).with_name('lattice_optimizer_exact.json').write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps({'checks': checks, 'original_shape': original,
                      'family_summary': [{k: x[k] for k in ['t', 'N', 'one_known_realization_N', 'c', 'h', 'indices', 'count_calls']} for x in family],
                      'wall_seconds': output['wall_seconds']}, indent=2))


if __name__ == '__main__':
    main()

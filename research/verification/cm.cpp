// Check the elementary height criterion in notes/cm-vf.tex.
// An input d tests the negative fundamental discriminant -d. The proof
// then works at all conductors over the corresponding quadratic field.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Please compile this verifier with assertions enabled.
#endif

namespace cm {
using u32 = uint32_t;
using u64 = uint64_t;
using U = __uint128_t;
constexpr u64 scale = u64(1) << 32;
constexpr u64 denom = u64(1) << 48;
constexpr int block_size = 1 << 17;
constexpr int limit = 1 << 30;

u64 root(u64 x) {
  u64 a = 0;
  for (u64 b = u64(1) << 31; b; b >>= 1)
    if ((a + b) * (a + b) <= x)
      a += b;
  return a;
}
struct Report {
  u64 fields = 0, forms = 0;
  // Maximum of each rounded upper bound in thousandths. At equality
  // keep the largest absolute discriminant attaining this rounded bound.
  std::pair<int, int> first{}, second{};
  void merge(const Report &b) {
    fields += b.fields;
    forms += b.forms;
    first = std::max(first, b.first);
    second = std::max(second, b.second);
  }
  void verify(int d, u32 h, u64 sum, int genus) {
    assert(d >= 3 && d <= limit && h > 0 && h >= (u32)genus);
    assert(sum > 0 && sum <= scale * h);
    int n = 31 - __builtin_clz((u32)d);
    u64 t = u64(d) * scale, r = root(t - 1) + 1;
    assert((r - 1) * (r - 1) < t && t <= r * r);
    // Y <= (11/21) * (r/2^16) * sum/(2^32 h).
    // For L=Q(j) at conductor 1, d_L >= (1-genus/h)*n/3.
    U a = U(11) * r * sum, b = U(7) * denom * (h - genus) * n,
      c = U(21) * denom * h;
    assert(a <= b + 13 * c);
    int raw = (1000 * a + c - 1) / c;
    int fixed = a > b ? (1000 * (a - b) + c - 1) / c : 0;
    assert(raw < 100000 && fixed <= 13000);
    first = std::max(first, {raw, d});
    second = std::max(second, {fixed, d});
    fields++;
    forms += h;
  }
};

// Accumulate all reduced forms with d=4ac-b^2 in [lo,hi]. A form at
// b=0, b=a, or a=c contributes once. All other b>0 have both signs.
struct Block {
  std::vector<u32> count;
  std::vector<u64> weighted;
  std::vector<unsigned char> primes, repeated;
  std::vector<int> residual;
  void forms(int lo, int hi) {
    assert(1 <= lo && lo <= hi && hi <= limit);
    count.assign(hi - lo + 1, 0);
    weighted.assign(hi - lo + 1, 0);
    for (int a = 1; 3 * a * a <= hi; a++) {
      const u64 w = (scale + a - 1) / a;
      for (int b = 0; b <= a; b++) {
        const int base = 4 * a * a - b * b, step = 4 * a;
        int d = base;
        if (d < lo)
          d += ((lo - d + step - 1) / step) * step;
        if (d == base && d <= hi) {
          count[d - lo]++;
          weighted[d - lo] += w;
          d += step;
        }
        const int m = b == 0 || b == a ? 1 : 2;
        for (; d <= hi; d += step) {
          count[d - lo] += m;
          weighted[d - lo] += m * w;
        }
      }
    }
  }
  // Factor the odd parts. Divisibility by powers of two is handled
  // separately so the squarefree test applies also to d/4.
  void sieve(int lo, int hi, const std::vector<int> &ps) {
    int size = hi - lo + 1;
    primes.assign(size, 0);
    repeated.assign(size, 0);
    residual.resize(size);
    for (int d = lo; d <= hi; d++) {
      residual[d - lo] = d >> __builtin_ctz((u32)d);
      primes[d - lo] = !(d & 1);
    }
    for (int p : ps) {
      if (p * p > hi)
        break;
      for (int d = (lo + p - 1) / p * p; d <= hi; d += p) {
        int i = d - lo;
        primes[i]++;
        residual[i] /= p;
        if (residual[i] % p == 0)
          repeated[i] = 1;
      }
    }
    for (int i = 0; i < size; i++)
      primes[i] += residual[i] > 1;
  }
  bool fundamental(int lo, int d) const {
    // -d is 1 mod 4 and squarefree, or -d/4 is 2,3 mod 4
    // and squarefree.
    return !repeated[d - lo] &&
           (d % 4 == 3 || d % 16 == 4 || d % 16 == 8);
  }
  void run(int lo, int hi, const std::vector<int> &ps, Report &out) {
    forms(lo, hi);
    sieve(lo, hi, ps);
    for (int d = lo; d <= hi; d++) {
      int i = d - lo;
      if (fundamental(lo, d)) {
        assert(1 <= primes[i] && primes[i] <= 12);
        out.verify(d, count[i], weighted[i], 1 << (primes[i] - 1));
      }
    }
  }
};

std::vector<int> small_primes(int N) {
  std::vector<int> ps;
  for (int p = 3; p * p <= N; p += 2) {
    bool prime = true;
    for (int j : ps) {
      if (j * j > p)
        break;
      if (p % j == 0) {
        prime = false;
        break;
      }
    }
    if (prime)
      ps.push_back(p);
  }
  return ps;
}
Report compute(int N) {
  assert(N >= 4 && N <= limit);
  const auto ps = small_primes(N);
  Report total;
#pragma omp parallel
  {
    Block b;
    Report local;
#pragma omp for schedule(dynamic)
    for (int lo = 1; lo <= N; lo += block_size)
      b.run(lo, std::min(N, lo + block_size - 1), ps, local);
#pragma omp critical
    total.merge(local);
  }
  return total;
}
} // namespace cm

#ifndef TEST_CM
int main(int argc, char **argv) {
  int N = argc == 2 ? std::atoi(argv[1]) : 100000000;
  double start = omp_get_wtime();
  auto r = cm::compute(N);
  std::cout << "D <= " << N << " fields=" << r.fields << " forms=" << r.forms
            << " Y <= " << r.first.first << "/1000 at d=" << r.first.second
            << " Y-d_L <= " << r.second.first << "/1000 at d="
            << r.second.second << " seconds=" << omp_get_wtime() - start
            << std::endl;
}
#endif

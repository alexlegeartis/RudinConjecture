// Compare the segmented class count with an independent, single-d loop.
#define TEST_CM
#include "../verification/cm.cpp"
#include <array>
namespace {
using namespace cm;

void direct(int lo, int hi, const std::vector<int> &ps) {
  Block b;
  b.forms(lo, hi);
  b.sieve(lo, hi, ps);
  for (int d = lo; d <= hi; d++) {
    int m = d;
    bool ok = d % 4 == 3;
    if (d % 4 == 0) {
      m /= 4;
      ok = m % 4 == 1 || m % 4 == 2;
    }
    int w = 0, v = d;
    for (int p = 2; p * p <= d; p++) {
      if (m % (p * p) == 0)
        ok = false;
      if (v % p == 0) {
        w++;
        while (v % p == 0)
          v /= p;
      }
    }
    w += v > 1;
    int i = d - lo;
    assert(ok == b.fundamental(lo, d));
    if (ok)
      assert(w == b.primes[i]);
    u32 count = 0;
    u64 sum = 0;
    for (int a = 1; a * a <= d; a++) {
      for (int t = -a + 1; t <= a; t++) {
        if ((d + t * t) % (4 * a))
          continue;
        int c = (d + t * t) / (4 * a);
        if (c < a || (c == a && t < 0))
          continue;
        if (ok)
          assert(std::gcd(std::gcd(a, t), c) == 1);
        count++;
        sum += 1 + (scale - 1) / a;
      }
    }
    assert(count == b.count[i] && sum == b.weighted[i]);
  }
}
} // namespace

int main() {
  using namespace cm;
  auto ps = small_primes(500000);
  for (int i = 1; i <= 8000; i += 83)
    direct(i, i + 82, ps);
  direct(block_size - 100, block_size + 100, ps);
  direct(3 * block_size - 22, 3 * block_size + 24, ps);
  auto r = compute(2000000);
  assert(r.fields == 607931 && r.forms == 264547318);
  assert(r.first == std::make_pair(10902, 1949803));
  assert(r.second == std::make_pair(6969, 708));
  for (u64 k = 1; k < (u64(1) << 32); k = k * 3 / 2 + 1) {
    assert(root(k * k) == k);
    assert(root(k * k - 1) == k - 1);
  }
  std::cout << "Checked reduced forms, fundamental discriminants, prime "
               "supports, exact square roots and a two-million control run.\n";
}

// Independent arithmetic controls for the finite check over Q.
#define main vf_entry
#include "../verification/falsifiable.cpp"
#undef main
#include <random>
#include <sstream>

u64 direct(u64 n) {
  u64 r = 1;
  for (u64 p = 2; p * p <= n; p++) {
    if (n % p == 0) {
      r *= p;
      do {
        n /= p;
      } while (n % p == 0);
    }
  }
  return r * n;
}

void memberships(U n, u64 r) {
  assert(n && n <= limit && r <= cap[H]);
  assert(small<0>(n, r));
  assert(!small<0>(n, r - 1));
  assert(small<0>(n, cap[H]));
  if (n % 2 && n % 3 && n % 5) {
    assert(small<7>(n, r));
    assert(!small<7>(n, r - 1));
  }
}

int main() {
  setup(80);
  assert(cap[H] == 51709335171ULL);
  assert(top == 227396 && root == 3725);
  for (unsigned n = 1; n <= 300000; n++) {
    u64 r = direct(n);
    assert((maxp[n] != 0) == (r == n));
    memberships(n, r);
    if (r <= unsigned(root))
      assert(binary_search(row[r].a.begin(), row[r].a.end(), n));
  }
  u64 represented = 0;
  for (int r = 1; r <= root; r++)
    if (maxp[r]) {
      const List &l = row[r];
      assert(adjacent_find(l.a.begin(), l.a.end()) == l.a.end());
      for (U n : l.a) {
        assert(n <= limit && n % r == 0);
        U z = n;
        while (z > 1) {
          u64 d = gcd((u64)(z % r), u64(r));
          assert(d > 1);
          z /= d;
        }
      }
      for (int k = 0; k <= H; k++)
        assert(l.a.begin() + l.end[k] ==
               upper_bound(l.a.begin(), l.a.end(), U(1) << k));
      represented += l.a.size();
    }
  mt19937_64 g(379);
  for (unsigned i = 0; i < 100000; i++) {
    U n = (U(g()) << 16) + g() % 65536;
    if (!n)
      n++;
    for (auto &P : extra) {
      U a = n, b = n;
      bool hit = P.strip(a);
      assert(hit == (n % P.p == 0));
      while (b % P.p == 0)
        b /= P.p;
      assert(a == b);
    }
    u64 a = g() % 200000 + 1, b = g() % 200000 + 1;
    U z = U(a) * b;
    while (z <= limit / a && a > 1 && g() % 3)
      z *= a;
    while (z <= limit / b && b > 1 && g() % 3)
      z *= b;
    memberships(z, direct(a * b));
  }
  for (unsigned p :
       {2u, 3u, 5u, 7u, 19u, 31u, 101u, 6101u, 104729u, 1000000007u}) {
    assert(direct(p) == p);
    for (U n = p; n <= limit; n *= p)
      memberships(n, p);
  }
  // With a relaxed cap the final loops must find both 2^30 + 1 and 2^30 - 1.
  List one, two;
  auto single = [](List &l, int k) {
    l.a = {U(1) << k};
    for (int j = 0; j <= H; j++)
      l.end[j] = (j >= k);
  };
  single(one, 0);
  single(two, 30);
  auto original = cap;
  cap.fill(1ULL << 32);
  ostringstream log;
  streambuf *out = cerr.rdbuf(log.rdbuf());
  Stats positive, negative;
  pairs<1>(one, two, 2, 2, positive);
  cap.fill(32);
  pairs<1>(one, two, 2, 2, negative);
  cerr.rdbuf(out);
  cap = original;
  assert(positive.exceptions == 2 && negative.exceptions == 0);
  cout << "Verified both filters, radical comparisons, " << represented
       << " list entries and two positive controls." << endl;
}

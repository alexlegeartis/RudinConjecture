// Check van Frankenhuijsen's Conjecture 3.4 on rational triples of bounded
// height. All pruning uses integer inequalities. The hash table can only add
// work. Use make -C strong check-rational. See notes/rational-vf.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <gmp.h>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Please compile this verifier with assertions enabled.
#endif
using namespace std;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using U = __uint128_t;
constexpr U umax = ~U(0);
constexpr int first = 26, maxbits = 84;
int H;
U limit;
array<u64, maxbits + 1> cap;
string show(U x) {
  if (x < 10)
    return string(1, char('0' + x));
  return show(x / 10) + char('0' + x % 10);
}
u64 isqrt64(u64 x) {
  u64 a = 0;
  for (u64 s = 1ULL << 31; s; s /= 2)
    if ((a + s) * (a + s) <= x)
      a += s;
  return a;
}
u64 upper(int m) {
  if (m < first)
    return 0;
  // 0.69314 < log(2) < 0.69315. Hence 4 sqrt(m log 2)+1
  // exceeds b log 2 + z/100000.
  u64 a = 4 * isqrt64(u64(m) * 69314 * 100000) + 100000, b = a / 69315,
      z = a % 69315;
  assert(b <= u64(m));
  // exp(z/100000) >= 1 + z/100000 + (z/100000)^2/2.
  U t = (U(1) << (m - b)) * 20000000000ULL;
  return u64(t / (20000000000ULL + 200000 * z + z * z));
}
struct Prime {
  u32 p;
  U inv, cut;
  explicit Prime(u32 p) : p(p), inv(1), cut(umax / p) {
    for (int i = 0; i < 7; i++)
      inv *= 2 - U(p) * inv;
    assert(inv * p == 1);
  }
  bool strip(U &n) const {
    U h = n * inv;
    if (h > cut)
      return false;
    do {
      n = h;
      h *= inv;
    } while (h <= cut);
    return true;
  }
};
vector<Prime> primes;
vector<int> maxp;
const Prime three(3), five(5);
const Prime extra[] = {Prime(7),  Prime(11), Prime(13),
                       Prime(17), Prime(19), Prime(23)};
constexpr u32 wheel = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23;
constexpr u32 scale = 64;
constexpr int widebits = 23;
constexpr int filterbits = 21;
constexpr u32 hashcap = 65534;
struct Bucket {
  u16 min1 = 65535, min2 = 65535;
  u32 check = 0;
  void add(u32 r, u32 key) {
    if (r < min1) {
      min2 = min1;
      min1 = r;
      check = key;
    } else if (r < min2)
      min2 = r;
  }
  bool possible(u64 t, u32 key) const {
    return t >= min2 || (t >= min1 && key == check);
  }
};
vector<Bucket> filter, wide;
u64 hashkey(U n) {
  u64 x = u64(n) ^ u64(n >> 64) * 0xa24baed4963ee407ULL;
  return (x ^ (x >> 31)) * 0x9e3779b97f4a7c15ULL;
}
// Call use(n) once for every n <= limit with rad(n) = r.
// The caller ensures that r is squarefree.
template <class F> void enumerate(int r, U n, const F &use) {
  if (r == 1) {
    use(n);
    return;
  }
  int p = maxp[r];
  U end = limit / p;
  for (;;) {
    enumerate(r / p, n, use);
    if (n > end)
      break;
    n *= p;
  }
}
bool exact(U n, u64 t) {
  for (auto &P : primes) {
    if ((u64)P.p * P.p > t)
      break;
    if (P.strip(n))
      t /= P.p;
    if (n <= t)
      return true;
  }
  if (n <= t)
    return true;
  // All remaining primes exceed sqrt(t), so n can only be a prime power.
  // Testing for any representation n=z^i with z<=t suffices.
  mpz_t a;
  mpz_init(a);
  mpz_import(a, 1, 1, sizeof(n), 0, 0, &n);
  bool ok = false;
  if (mpz_perfect_power_p(a)) {
    mpz_t b;
    mpz_init(b);
    for (int i = 2; i <= H; i++)
      if (mpz_root(b, a, i) && mpz_cmp_ui(b, t) <= 0) {
        ok = true;
        break;
      }
    mpz_clear(b);
  }
  mpz_clear(a);
  return ok;
}
template <int removed> bool small(U n, u64 t) {
  assert(n && n <= limit);
  if constexpr (!(removed & 1)) {
    if (!(n & 1)) {
      unsigned a =
          u64(n) ? __builtin_ctzll(u64(n)) : 64 + __builtin_ctzll(u64(n >> 64));
      n >>= a;
      t /= 2;
    }
  }
  if constexpr (!(removed & 2))
    if (three.strip(n))
      t /= 3;
  if constexpr (!(removed & 4))
    if (five.strip(n))
      t /= 5;
  if (!t)
    return false;
  if (t <= hashcap) {
    u64 key = hashkey(n);
    if (!filter[key >> (64 - filterbits)].possible(t, u32(key)))
      return false;
  }
  // Second, coarser hash table to keep the large-radical tail cheap.
  for (auto &P : extra)
    if (P.strip(n))
      t /= P.p;
  if (!t)
    return false;
  if (n > (U(1) << 36) && t <= hashcap * scale) {
    u64 key = hashkey(n) * 0x94d049bb133111ebULL;
    if (!wide[key >> (64 - widebits)].possible((t + scale - 1) / scale,
                                               u32(key)))
      return false;
  }
  return exact(n, t);
}
struct List {
  vector<U> a;
  array<size_t, maxbits + 1> end;
  void init(int r) {
    a.clear();
    enumerate(r, U(r), [this](U n) { a.push_back(n); });
    sort(a.begin(), a.end());
    size_t j = 0;
    for (int k = 0; k <= H; k++) {
      U cap = U(1) << k;
      while (j < a.size() && a[j] <= cap)
        j++;
      end[k] = j;
    }
    assert(end[H] == a.size());
  }
};
vector<List> row;
struct Stats {
  u64 tried = 0, groups = 0, exceptions = 0;
  void report(U x, U y, int sign, u64 t) {
    exceptions++;
#pragma omp critical(report)
    cerr << "candidate " << show(x) << (sign > 0 ? " + " : " - ") << show(y)
         << " with third radical <= " << t << endl;
  }
  void add(const Stats &s) {
    tried += s.tried;
    groups += s.groups;
    exceptions += s.exceptions;
  }
};
template <int mask>
void block(const List &x, size_t a, size_t b, const List &y, size_t e, int k,
           u64 pos, u64 neg, Stats &st) {
  if (!e || a == b)
    return;
  if (!neg && x.a[b - 1] + y.a[e - 1] <= (U(1) << k))
    return;
  st.tried += (b - a) * e;
  for (size_t i = a; i < b; i++) {
    U u = x.a[i];
    for (size_t j = 0; j < e; j++) {
      U v = y.a[j];
      u64 plus = (u + v <= (U(1) << k)) ? neg : pos;
      if (plus && u + v <= limit && small<mask>(u + v, plus))
        st.report(u, v, 1, plus);
      if (neg && u != v && small<mask>(u < v ? v - u : u - v, neg))
        st.report(u, v, -1, neg);
    }
  }
}
template <int mask>
void pairs(const List &x, const List &y, u64 rs, int s, Stats &st) {
  st.groups++;
  for (int k = H; k >= first - 1; k--) {
    if (cap[min(k + 1, H)] < rs * s)
      break;
    u64 neg = cap[k] / rs;
    if (neg < (u64)s)
      neg = 0;
    u64 pos = cap[min(k + 1, H)] / rs;
    block<mask>(x, x.end[k - 1], x.end[k], y, y.end[k], k, pos, neg, st);
    block<mask>(y, y.end[k - 1], y.end[k], x, x.end[k - 1], k, pos, neg, st);
  }
}
using PairFn = void (*)(const List &, const List &, u64, int, Stats &);
PairFn funcs[] = {pairs<0>, pairs<1>, pairs<2>, pairs<3>,
                  pairs<4>, pairs<5>, pairs<6>, pairs<7>};
int top, root;
void setup(int bits) {
  H = bits;
  assert(26 <= H && H <= maxbits && sizeof(unsigned long) >= 8);
  limit = U(1) << H;
  for (int k = 0; k <= H; k++)
    cap[k] = upper(k);
  assert(is_sorted(cap.begin(), cap.begin() + H + 1));
  top = isqrt64(cap[H]);
  root = 0;
  while ((u64)(root + 1) * (root + 1) * (root + 1) <= cap[H])
    root++;
  cerr << "bits=" << H << " cap=" << cap[H] << " top=" << top
       << " root=" << root << endl;
  int maxR = max(top, int(hashcap * scale));
  maxp.resize(maxR + 1);
  for (int i = 2; i <= maxR; i++)
    if (!maxp[i]) {
      if (i > 5 && i <= top)
        primes.emplace_back(i);
      for (int j = i; j <= maxR; j += i)
        maxp[j] = i;
    }
  for (int i = 2; i * i <= maxR; i++)
    for (int j = i * i; j <= maxR; j += i * i)
      maxp[j] = 0;
  maxp[1] = 1;
  filter.resize(1 << filterbits);
  u64 count = 0;
  for (int r = 1; r <= (int)hashcap; r++)
    if (maxp[r] && gcd(r, 30) == 1) {
      enumerate(r, (U)r, [&](U n) {
        u64 key = hashkey(n);
        filter[key >> (64 - filterbits)].add(r, key);
        count++;
      });
    }
  cerr << "filter inputs=" << count << endl;
  wide.resize(1 << widebits);
  count = 0;
  for (u32 r = 1; r <= hashcap * scale; r++)
    if (maxp[r] && gcd(r, wheel) == 1) {
      enumerate(r, (U)r, [&](U n) {
        if (n <= (U(1) << 36))
          return;
        u64 key = hashkey(n) * 0x94d049bb133111ebULL;
        wide[key >> (64 - widebits)].add((r + scale - 1) / scale, u32(key));
        count++;
      });
    }
  cerr << "second filter inputs=" << count << endl;
  row.resize(root + 1);
  for (int r = 1; r <= root; r++)
    if (maxp[r])
      row[r].init(r);
}
int main(int argc, char **argv) {
  setup(argc >= 2 ? atoi(argv[1]) : 80);
  Stats total;
  double t0 = omp_get_wtime();
#pragma omp parallel
  {
    Stats st;
    List temp;
#pragma omp for schedule(dynamic, 1)
    for (int s = 2; s <= top; s++)
      if (maxp[s]) {
        if (s > root)
          temp.init(s);
        const List &y = s > root ? temp : row[s];
        int bound = min((u64)(s - 1), cap[H] / s / s);
        for (int r = 1; r <= bound; r++)
          if (maxp[r] && gcd(r, s) == 1) {
            u64 rs = u64(r) * s;
            int mask = (rs % 2 == 0) + 2 * (rs % 3 == 0) + 4 * (rs % 5 == 0);
            funcs[mask](row[r], y, rs, s, st);
          }
        if (s == 1001 || s == 5003 || s == 10007 || s == 30011 || s == 60013 ||
            s == 150001) {
#pragma omp critical(report)
          cerr << "s=" << s << " time=" << omp_get_wtime() - t0
               << " thread pairs=" << st.tried << endl;
        }
      }
#pragma omp critical
    total.add(st);
  }
  cout << "H=" << H << " groups=" << total.groups << " pairs=" << total.tried
       << " candidates=" << total.exceptions
       << " seconds=" << omp_get_wtime() - t0 << endl;
  return total.exceptions > 0;
}

// Exclude a range of primitive steps. See ../notes/rank-window.md.
// Each 'false' from the arithmetic tests just retains the quartet.
// All pruning, including the height comparison, is integral.
#pragma once
#include <gmpxx.h>
#include <omp.h>

#include <algorithm>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using i64 = long long;
using u64 = unsigned long long;

#ifdef NDEBUG
#error Please compile this verifier with assertions enabled.
#endif
// We use identical arithmetic routines for the finite calculations.
// W is the length of the list of positive candidate positions. L is the
// (possibly looser) span used in all arithmetic exclusions.
#if defined(LARGE_WINDOW) && defined(EARLY_WINDOW)
#error The two flags select different calculations.
#endif
#ifdef EARLY_WINDOW
constexpr bool early_window = true;
#else
constexpr bool early_window = false;
#endif
#ifdef RECORD_WINDOW
constexpr int K = 9;
#else
constexpr int K = early_window ? 13 : 21;
#endif
#ifdef LARGE_WINDOW
constexpr bool large_window = true;
#else
constexpr bool large_window = false;
#endif
#ifdef FACTOR_WINDOW
static_assert(large_window);
constexpr int stride = 195;
#elif defined(RECORD_WINDOW)
constexpr int stride = 12;
#elif defined(SPECTRAL_WINDOW)
constexpr int stride = 101;
#elif defined(WIDE_WINDOW)
static_assert(large_window);
constexpr int stride = 169;
#else
constexpr int stride = large_window ? 144 : 90;
#endif
#ifdef RECORD_WINDOW
static_assert(early_window);
constexpr int W = stride * (K - 1);
#else
constexpr int W = early_window ? 156 : stride * (K - 1);
#endif
constexpr int L = large_window ? 6000 : W;
// Both spectral targets apply the same necessary test to a recovered slope.
#ifdef SPECTRAL_WINDOW
static_assert(!large_window && !early_window && K == 21 && W == 2020 && L == W);
constexpr bool spectral_window = true;
#elif defined(RECORD_WINDOW)
static_assert(early_window && K == 9 && W == 96 && L == W);
constexpr bool spectral_window = true;
#else
constexpr bool spectral_window = false;
#endif
#if defined(FACTOR_WINDOW) || defined(EARLY_FACTOR)
#ifdef EARLY_FACTOR
static_assert(early_window);
#endif
constexpr int HEIGHT_BITS = 16000;
#elif defined(SPECTRAL_WINDOW) || defined(RECORD_WINDOW)
constexpr int HEIGHT_BITS = 4000;
#else
constexpr int HEIGHT_BITS = large_window || early_window ? 7500 : 3200;
#endif
static const mpz_class low(early_window ? "2" : "400000000000000000000000");
constexpr int MAXT = 32, MWPRIMES = early_window && !spectral_window ? 48 : (large_window ? 40 : 32),
              TORSIONP = large_window ? 110 : 36, MAXM = 255;
constexpr int SIEVEWORDS = (2 * L + 64) / 64;
static_assert(W <= L && L <= 6000 && (!large_window || K == 21));
static_assert(sizeof(long) >= 8 && sizeof(u64) == 8);
int bits(u64 a) { return a ? 64 - __builtin_clzll(a) : 0; }
int bits(const mpz_class &a) { return mpz_sizeinbase(a.get_mpz_t(), 2); }
int posmod(i64 a, int p) {
  int v = a % p;
  return v < 0 ? v + p : v;
}
const int B = bits(L);
// Height bound for x(S), in bits. See the two span estimates in the note.
const int HEIGHT = (early_window && spectral_window) ? 4600 : (large_window || spectral_window) ? HEIGHT_BITS + HEIGHT_BITS / 20 + 6 * B + 8
                                                      : 2 * HEIGHT_BITS + 6 * B + 4;
constexpr int RP = early_window ? 1000 : 3 * L;
vector<int> ps;
vector<int> factors[L + 1];
struct Stats {
  i64 count = 0, satFail = 0, torsFail = 0, dependent = 0, locFail = 0,
      rankFail = 0, success = 0, fail = 0;
  int large = 0;
  void add(const Stats &s) {
    count += s.count;
    satFail += s.satFail;
    torsFail += s.torsFail;
    dependent += s.dependent;
    locFail += s.locFail;
    rankFail += s.rankFail;
    success += s.success;
    fail += s.fail;
    large = max(large, s.large);
  }
  void show(bool second = false) {
    cout << "shapes=" << count << " satFail=" << satFail
         << " torsFail=" << torsFail << " dependent=" << dependent
         << " rankFail=" << rankFail << " locFail=" << locFail
         << " sieveFail=" << fail << " accepted=" << success
         << (second ? " maxIndexBound=" : " maxMultiplierBound=") << large
         << endl;
  }
};
struct Quart {
  int b, c, d, u, v;
  Quart(int b, int c, int d)
      : b(b), c(c), d(d), u(b * (d - c)), v(c * (d - b)) {}
};
struct Prime {
  int p;
  vector<int> inv, leg, trace;
  vector<u64> masks;
  void init(int prime, bool small) {
    p = prime;
    leg.assign(p, -1);
    inv.resize(p);
    leg[0] = 0;
    inv[1] = 1;
    for (int i = 1; i <= p / 2; i++) leg[i * i % p] = 1;
    for (int i = 2; i < p; i++) inv[i] = p - (p / i) * inv[p % i] % p;
    if (small) {
      trace.resize(p);
      for (int a = 2; a < p; a++)
        for (int x = 0; x < p; x++)
          trace[a] += leg[x] * leg[(x + 1) % p] * leg[(x + a) % p];
    } else {
      masks.resize(p * SIEVEWORDS);
      for (int a = 0; a < p; a++) {
        int t = posmod(1 - a * L, p);
        for (int r = 0; r <= 2 * L; r++) {
          if (leg[t] >= 0) masks[a * SIEVEWORDS + (r >> 6)] |= 1ULL << (r & 63);
          t += a;
          if (t >= p) t -= p;
        }
      }
    }
  }
  struct Point {
    int x, y;
  };
  Point sum(Point a, Point b, int u, int v) const {
    if (a.x < 0) return b;
    if (b.x < 0) return a;
    int slope;
    if (a.x != b.x)
      slope = posmod((a.y - b.y) * inv[posmod(a.x - b.x, p)], p);
    else {
      if (a.y != b.y || !a.y) return {-1, 0};
      slope = posmod(
          (3LL * a.x * a.x + 2LL * (u + v) * a.x + u * v) * inv[2 * a.y % p],
          p);
    }
    int x = posmod(slope * slope - u - v - a.x - b.x, p);
    return {x, posmod(slope * (a.x - x) - a.y, p)};
  }
};
Prime tors[TORSIONP], sieve[MWPRIMES];
int8_t squaretable[L + 1][L + 1];
void init() {
  for (int i = 2; i <= RP; i++) {
    bool flag = 1;
    for (int d = 2; d * d <= i; d++)
      if (i % d == 0) {
        flag = 0;
        break;
      }
    if (flag) {
      ps.push_back(i);
      if (i <= L) {
        for (int j = i; j <= L; j += i) factors[j].push_back(i);
        for (int j = 1; j <= i / 2; j++) squaretable[i][j * j % i] = 1;
      }
    }
  }
  for (int z = 0; z < TORSIONP; z++) tors[z].init(ps[z + 1], true);
  int f = upper_bound(ps.begin(), ps.end(), large_window ? 149 : 2 * L) -
          ps.begin();
  assert((int)ps.size() >= f + MWPRIMES);
  for (int z = 0; z < MWPRIMES; z++) sieve[z].init(ps[z + f], false);
}
bool oddTorsionExcluded(const Quart &q, int count = 36) {
  assert(count <= TORSIONP);
  int g = 0;
  // Scale x by u to count points on y^2 = u^3 x(x+1)(x+v/u).
  for (int i = 0; i < count; i++) {
    const auto &P = tors[i];
    int p = P.p, u = q.u % p, v = q.v % p;
    if (u == v || !u || !v) continue;
    int ord = p + 1 + P.leg[u] * P.trace[v * P.inv[u] % p];
    g = gcd(g, ord >> __builtin_ctz(ord));
    if (g == 1) return true;
  }
  return false;
}
struct Lin {
  u64 row[64];
  u64 mask = 0;
  int rank = 0;
  bool add(u64 v) {
    while (v) {
      int i = __builtin_ctzll(v);
      if (!(mask >> i & 1)) {
        mask |= 1ULL << i;
        row[i] = v;
        rank++;
        return true;
      }
      v ^= row[i];
    }
    return false;
  }
};
bool isSquare(i64 z) {
  i64 lo = 0, hi = (i64)L * L;
  while (hi - lo > 1) {
    i64 mid = (lo + hi) / 2;
    if (mid * mid < z)
      lo = mid;
    else
      hi = mid;
  }
  return hi * hi == z;
}
struct Selmer {
  int p[MAXT], k;
  int e[3];  // x, x+u, x+v
  // Local squareclass, low bit for valuation parity, high bits for units.
  int lb(int r, i64 x) const {
    if (r == -1) return x < 0;
    if (r == 2) {
      int v = __builtin_ctzll((u64)x);
      return (((u64)x >> v) & 6) + (v & 1);
    }
    int a = x % r, b = 0;
    while (!a) {
      x /= r;
      b ^= 1;
      a = x % r;
    }
    if (a < 0) a += r;
    return b + 2 * (1 - squaretable[r][a]);
  }
  void support(const Quart &q) {
    k = 2;
    p[0] = -1;
    p[1] = 2;
    e[0] = 0;
    e[1] = q.u;
    e[2] = q.v;
    for (int z : {q.b, q.c, q.d, q.d - q.b, q.d - q.c, q.c - q.b}) {
      for (int l : factors[z]) {
        int j = 1;
        while (j < k && p[j] != l) j++;
        if (j == k) {
          assert(k < MAXT);
          p[k++] = l;
        }
      }
    }
  }
  // Certify an upper rank bound and independence of T and the
  // two generators of E[2] modulo doubles.
  bool certify(const Quart &q, Stats &st, int maxrank = 1) {
    support(q);
    const int u = q.u, v = q.v;
    i64 pairs[4][2] = {{(i64)u * v, u},
                       {-u, -(i64)u * (v - u)},
                       {-v, u - v},
                       {q.b * q.c, q.b * q.d}};
    Lin cls, rel;
    u64 g[4] = {};
    for (int i = 0; i < k; i++) {
      for (int j = 0; j < 4; j++)
        for (int t = 0; t < 2; t++)
          g[j] |= u64(lb(p[i], pairs[j][t]) & 1) << (k * t + i);
    }
    for (auto a : g) cls.add(a);
    if (cls.rank < 3) {
      st.dependent++;
      return false;
    }
    // At the real place signs must agree
    rel.add(1ULL | (1ULL << k));
    for (int i = 1; i < k; i++) {
      int r = p[i], d = r == 2 ? 3 : 2;
      Lin sub;
      for (auto &a : pairs) sub.add(lb(r, a[0]) | (lb(r, a[1]) << d));
      if (sub.rank < d) {
        for (i64 pp = 1; sub.rank < d && pp <= (i64)v * r * r; pp *= r) {
          for (int off : e) {
            for (int w = 1; w <= min(2 * r, 16) && sub.rank < d; w++) {
              i64 x = pp * w - off;
              if (!x || !(x + u) || !(x + v)) continue;
              int a = lb(r, x), b = lb(r, x + u);
              if ((a ^ b) == lb(r, x + v)) sub.add(a | (b << d));
            }
            if (sub.rank == d) break;
          }
        }
      }
      assert(sub.rank <= d);
      if (sub.rank < d) {
        st.locFail++;
        continue;
      }
      u64 rows[6] = {};
      for (int j = 0; j < k; j++) {
        int m = lb(r, p[j]);
        for (int l = 0; l < d; l++) rows[l] |= u64(m >> l & 1) << j;
      }
      for (int l = 0; l < d; l++) rows[d + l] = rows[l] << k;
      // Reduce coordinate functionals modulo the local image.
      for (int l = 0; l < d * 2; l++)
        if (sub.mask >> l & 1) {
          u64 v = sub.row[l] >> l >> 1;
          for (int b = l + 1; v; b++, v >>= 1)
            if (v & 1) rows[b] ^= rows[l];
        }
      for (int l = 0; l < d * 2; l++)
        if (!(sub.mask >> l & 1)) rel.add(rows[l]);
      assert(rel.rank <= 2 * k - 3);
      if (rel.rank >= 2 * k - 2 - maxrank) return true;
      if (rel.rank + 2 * (k - 1 - i) < 2 * k - 2 - maxrank) {
        st.rankFail++;
        return false;
      }
    }
    st.rankFail++;
    return false;
  }
  bool saturated(const Quart &q) {
    // R with [odd prime]R=T would give square divisors at all four indices.
    // D[j] will be the largest square divisor of the product of the gaps.
    int gaps[4][3] = {{q.b, q.c, q.d},
                      {q.b, q.c - q.b, q.d - q.b},
                      {q.c, q.c - q.b, q.d - q.c},
                      {q.d, q.d - q.b, q.d - q.c}};
    int a[4] = {0, q.b, q.c, q.d};
    i64 D[4];
    for (int j = 0; j < 4; j++) {
      i64 n = 1;
      for (int x : gaps[j]) n *= x;
      i64 d = n;
      for (int t = 1; t < k; t++)
        if (lb(p[t], n) & 1) d /= p[t];
      D[j] = d;
      for (int l = 0; l < j; l++)
        if (max(d, D[l]) <= a[j] - a[l]) return true;
    }
    // Enumerate the square divisors at both endpoints.
    vector<i64> d[2];
    for (int j = 0; j < 2; j++) {
      d[j].push_back(1);
      i64 rat = D[3 * j];
      for (int t = 1; t < k; t++) {
        int z = p[t] * p[t];
        int sz = d[j].size();
        i64 mult = 1;
        while (rat % z == 0) {
          rat /= z;
          mult *= z;
          for (int l = 0; l < sz; l++) d[j].push_back(mult * d[j][l]);
        }
      }
      assert(rat == 1);
    }
    for (i64 x : d[0])
      for (i64 y : d[1])
        if (x != y && (x - y) % q.d == 0) {
          i64 Q = (y - x) / q.d;
          if (gcd(x, Q) > 1) continue;
          bool ok = 1;
          for (int j = 1; j <= 2; j++) {
            i64 z = x + Q * a[j];
            assert(z > 0);
            if (D[j] % z || !isSquare(z)) {
              ok = 0;
              break;
            }
          }
          if (ok) return false;
        }
    return true;
  }
};
// Return the last positive odd m with m^2 * num <= den. The sentinel
// MAXM + 1 means we cannot certify exclusion using the finite table.
int multiplierBound(int num, int den) {
  static_assert(MAXM % 2 == 1);
  assert(num > 0 && den > 0);
  // Test the first omitted odd multiplier before using the table.
  if ((i64)(MAXM + 2) * (MAXM + 2) * num <= den) return MAXM + 1;
  int m = 1;
  while ((i64)m * m * num <= den) m += 2;
  return m - 2;
}
// Homogeneous abscissae. Keep the same polynomials over the integers
// and modulo p. No division is performed in the recurrence.
template<class Z> struct XZ { Z x, z; };

template<class Z, class Reduce>
XZ<Z> twiceX(const XZ<Z> &a, Z u, Z v, Reduce red) {
  const auto &[x,z] = a;
  Z w = red(x*x - red(u*v)*z*z);
  return {red(w*w), red(4*x*z*red(x+u*z)*red(x+v*z))};
}

// The constant term of R divided by its leading coefficient is the
// product x((j+1)T+jT) x(T). The known difference has x(T)=bc.
template<class Z, class Reduce>
XZ<Z> nextX(const XZ<Z> *a, int m, Z b, Z u, Z v, Reduce red) {
  int j = m/2;
  if (!(m & 1)) return twiceX(a[j], u, v, red);
  const auto &[x,z] = a[j];
  const auto &[y,w] = a[j+1];
  Z t = red(x*y - red(u*v)*z*w), d = red(x*w-y*z);
  return {red(t*t), red(b*d*d)};
}

inline mpz_class exactZ(mpz_class z) { return z; }

int maxIndex(const Quart &q) {
  // h=log2 max(X,Z). Cd,Cu satisfy h([2]P) in [4h-Cd,4h+Cu].
  int cv = bits(q.v);
  int cd = 4 * (2 + bits(q.u) + bits(q.v) + bits(q.v - q.u)) + cv + 2;
  int cu = 4 * bits(q.v + 1) + 4;
  mpz_class x = q.b * q.c, z = 1;
  for (int k = 1; k <= 4; k++) {
    auto t = twiceX<mpz_class>({x,z}, q.u, q.v, exactZ);
    if (t.x == 0 || t.z == 0) return MAXM + 1;
    mpz_class g = gcd(t.x, t.z);
    x = t.x / g;
    z = t.z / g;
    int num = 3 * (max(bits(x), bits(z)) - 1) - cd;
    if (num > 0 && (k >= 3 || num >= 120)) {
      int den = (3 * HEIGHT + cu) * (1 << (2 * k));
      return multiplierBound(num, den);
    }
  }
  return MAXM + 1;
}
// At a surviving small multiple the reduced slope is ±q/a₀.
// Check directly whether this progression could contain the original list.
bool shortImpossible(const mpq_class &slope, int h) {
  mpq_class step = slope / h;
  mpz_class q = abs(step.get_num()), a = step.get_den();
  if (q == 24 || q % 8 != 0 || q == 0) return true;
  constexpr int last = 248, length = (3 * last * last - 2 * last) / 8;
  vector<int> left{0}, right{0};
  for (int e : {-1, 1}) {
    auto &side = e < 0 ? left : right;
    mpz_class value = a, diff = e * q;
    for (int i = 1; i <= length && side.size() < last; i++) {
      value += diff;
      if (value < 0) break;
      if (mpz_perfect_square_p(value.get_mpz_t())) side.push_back(i);
    }
  }
  // Use the closest i hits on the left and the closest j on the right.
  for (int i = 0; i < (int)left.size(); i++)
    for (int j = 0; j < (int)right.size(); j++) {
      int k = i + j + 1;
      // The same small table must also be valid for the eight records.
      if (k < (early_window ? 5 : 13) || k > last) continue;
      int bound = 3*k*k - 2*k;
      if (k < 13 && (k & 1)) bound -= 2*k - 1; // exact 8*t_k
      if (8 * (left[i] + right[j]) <= bound)
        return false;
    }
  return true;
}
bool tiny(const Quart &q, int m, int h) {
  if (m > 17) return false;
  XZ<mpz_class> a[18];
  mpz_class b = q.b * q.c;
  a[1] = {b,1};
  for (int i = 2; i <= m; ++i)
    a[i] = nextX<mpz_class>(a,i,b,q.u,q.v,exactZ);
  if (a[m].z == 0) return false;
  mpq_class slope(a[m].x - b*a[m].z, b*q.d*a[m].z);
  slope.canonicalize();
  if (spectral_window) return shortImpossible(slope, h);
  return abs(slope.get_num()) < low;
}
bool modular(const Quart &q, Stats &st) {
  int lim = maxIndex(q);
  st.large = max(st.large, lim);
  if (lim > MAXM) return false;
  if (lim <= 1) return true;
  // allow either orientation and any dilation h. The potential extra
  // indices are in [-L,L] relative to the starting point of the quartet.
  u64 allowed[(MAXM / 2 + 1) * SIEVEWORDS];
  const u64 *batch[10][MAXM + 1];
  bool live[MAXM + 1];
  for (int h = 1; h <= L / q.d; h++) {
    int alive = lim / 2, done = 0;
    for (int m = 3; m <= lim; m += 2) live[m] = true;
    for (int i = 0; i < MWPRIMES && alive; i++) {
      auto &P = sieve[i];
      int p = P.p, u = q.u % p, v = q.v % p, bc = q.b * q.c % p,
          Delta = bc * q.d % p;
      if (!u || !v || u == v || (h * Delta) % p == 0) continue;
      // All reduced factors are below p. Even 4*p^4 fits in int64.
      assert(p < 10000);
      auto red = [p](i64 n) -> i64 { return posmod(n, p); };
      XZ<i64> x[MAXM+1];
      x[1] = {bc,1};
      int coeff = P.inv[h * Delta % p];
      for (int m = 2; m <= lim && alive; ++m) {
        x[m] = nextX<i64>(x,m,bc,u,v,red);
        if (!(m & 1) || !live[m]) continue;
        // A zero denominator uses the all-ones mask.
        auto [X,Z] = x[m];
        int a = !Z ? 0 : posmod((X * P.inv[Z] % p - bc) * coeff, p);
        const u64 *mask = &P.masks[a * SIEVEWORDS];
        // Intersect the first ten masks together before counting bits.
        if (done < 10) {
          batch[done][m] = mask;
          if (done < 9) continue;
        }
        u64 *rem = &allowed[(m / 2) * SIEVEWORDS];
        int count = 0;
        if (done == 9) {
          for (int w = 0; w < SIEVEWORDS; w++) {
            rem[w] = batch[0][m][w] & batch[1][m][w] & batch[2][m][w] &
                     batch[3][m][w] & batch[4][m][w] & batch[5][m][w] &
                     batch[6][m][w] & batch[7][m][w] & batch[8][m][w] &
                     batch[9][m][w];
          }
        } else {
          for (int w = 0; w < SIEVEWORDS; w++) rem[w] &= mask[w];
        }
        for (int w = 0; w < SIEVEWORDS; w++)
          count += __builtin_popcountll(rem[w]);
        // The shortest record has only five hits in this window.
        constexpr int required = (early_window && spectral_window) ? 5 : K;
        if (count < required) {
          live[m] = false;
          alive--;
        }
      }
      done++;
    }
    if (alive)
      for (int m = 3; m <= lim; m += 2)
        if (live[m] && !tiny(q, m, h)) return false;
  }
  return true;
}
bool forbidden(const Quart &q, Stats &st) {
  st.count++;
  Selmer S;
  if (!S.certify(q, st)) return false;
  if (!S.saturated(q)) {
    st.satFail++;
    return false;
  }
  if (!oddTorsionExcluded(q)) {
    st.torsFail++;
    return false;
  }
  if (!modular(q, st)) {
    st.fail++;
    return false;
  }
  st.success++;
  return true;
}

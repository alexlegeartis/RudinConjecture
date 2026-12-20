// Build a table of certified exclusions, then run one prefix recursion.
// See spectral.md for the two spectral targets and ../notes/rank-window.md for older ones.
#include "quartet.hpp"
#ifdef SPECTRAL_WINDOW
#include <array>
#endif
#ifdef LARGE_WINDOW
#include "rank_two.hpp"
#endif
constexpr int words = W / 64 + 1;
struct Row {
  u64 x[words];
  void insert(int a) { x[a / 64] |= 1ULL << (a % 64); }
  int first(int j = 0) const {
    for (int b = j; b < words; b++)
      if (x[b]) return b * 64 + __builtin_ctzll(x[b]);
    return W + 1;
  }
  void remove(int a) { x[a / 64] &= ~(1ULL << (a % 64)); }
  // Reserve positions last,...,h+1 as late as their bounds permit.
  // Any feasible next hit lies at or below the returned limit.
  int limit(int h, int last) const {
    // The four shortest records use only their span, with no prefix cap.
    const bool prefix = !early_window || (spectral_window && last + 1 >= K);
    int hi = W;
    for (int i = last; i > h; --i) {
      if (prefix) hi = min(hi, i * stride);
      if (hi < i) return -1;
      int j = hi / 64;
      u64 y = x[j] & (~0ULL >> (63 - hi % 64));
      while (!y) {
        if (j == 0) return -1;
        y = x[--j];
      }
      hi = 64 * j + 62 - __builtin_clzll(y);
    }
    return prefix ? min(hi, h * stride) : hi;
  }
  // Intersect with the set represented by r translated by t.
  void adj(const Row &r, int t) {
    int a = t / 64, h = t % 64;
    if (!h) {
      for (int i = a; i < words; i++) x[i] &= r.x[i - a];
    } else {
      x[a] &= r.x[0] << h;
      for (int i = a + 1; i < words; i++)
        x[i] &= (r.x[i - a] << h) | (r.x[i - a - 1] >> (64 - h));
    }
    for (int i = 0; i < a; i++) x[i] = 0;
  }
};
vector<Row> allow;
size_t at(int a, int b) { return b * (b - 1) / 2 + a; }
// Untested shapes are allowed throughout the search.
constexpr int cutoff = 1212, edge = 64;
void precompute() {
  init();
  cout << "Checking rank-one exclusions through d=" << W << endl;
  Stats all;
  vector<vector<u64>> reject(W + 1);
  // For each d store one bit per pair b<c with gcd(b,c,d)=1.
#pragma omp parallel
  {
    Stats st;
#pragma omp for schedule(dynamic)
    for (int d = 3; d <= W; d++) {
      auto &v = reject[d];
      v.resize(at(0, d) / 64 + 1);
      // A skipped shape has a zero rejection bit and stays available.
      const int limit = spectral_window && d > cutoff ? edge : d - 1;
      for (int b = 1; b <= limit; b++)
        for (int c = b + 1; c <= d - b; c++)
          if (gcd(b, gcd(c, d)) == 1) {
            if (forbidden(Quart(b, c, d), st)) {
              size_t i = at(b, c);
              v[i / 64] |= 1ULL << (i % 64);
            }
          }
    }
#pragma omp critical
    all.add(st);
  }
#ifdef SPECTRAL_WINDOW
  // Hints only. Each triple goes through the same arithmetic as the short
  // shapes. An unsuccessful test cannot set a rejection bit.
  constexpr array<int,3> hints[] = {
    {310,323,1222}, {465,472,1232}, {74,759,1240}, {161,244,1245},
    {369,616,1273}, {178,1011,1309}, {67,841,1314}, {287,871,1314},
    {195,976,1331}, {221,957,1334}, {304,371,1340}, {143,612,1340},
    {392,471,1343}, {91,865,1376}, {112,299,1377}, {139,987,1378},
    {69,1085,1384}, {483,605,1403}, {167,1003,1406}, {127,1219,1452},
    {179,564,1463}, {182,747,1469}, {82,203,1474}, {122,1243,1475},
    {99,806,1477}, {98,1275,1498}, {148,737,1501}, {104,1281,1507},
    {86,1314,1535}, {273,697,1544}, {73,1334,1552}, {225,1148,1562},
    {97,1339,1566}, {175,1243,1572}, {111,722,1573}, {299,724,1575},
    {447,530,1577}, {186,1079,1577}, {327,404,1603}, {190,1248,1633},
    {343,508,1635}, {193,1200,1643}, {298,933,1651}, {358,851,1653},
    {247,828,1660}, {104,1413,1661}, {357,596,1673}, {103,1269,1696},
    {269,722,1713}, {364,768,1717}, {98,1331,1737}, {221,686,1740},
    {116,915,1751}, {208,595,1763}, {135,1078,1763}, {112,1445,1767},
    {137,1326,1769}, {188,1115,1773}, {172,1065,1805}, {139,1378,1829},
    {161,913,1833}, {268,1165,1833}, {248,815,1863}, {609,679,1870},
    {130,1309,1881}, {393,731,1898}, {510,763,1903}, {178,1079,1921},
    {372,493,1936}
  };
  for (auto [b,c,d] : hints) {
    assert(edge < b && b < c && b+c <= d && cutoff < d && d <= W);
    assert(gcd(b,gcd(c,d)) == 1);
    if (forbidden(Quart(b,c,d), all)) {
      size_t i = at(b,c);
      reject[d][i / 64] |= 1ULL << (i % 64);
    }
  }
#endif
  all.show();
  allow.resize((W + 1) * W / 2 + (W + 1));
  i64 total = 0;
#pragma omp parallel for schedule(dynamic, 4) reduction(+ : total)
  for (int c = 2; c < W; c++)
    for (int b = 1; b < c; b++) {
      Row &ro = allow[at(b, c)];
      int g = gcd(b, c);
      for (int d = c + 1; d <= W; d++) {
        int h = gcd(g, d);
        int i = b, j = c;
        if (b + c > d) i = d - c, j = d - b;
        size_t r = at(i / h, j / h);
        if (!(reject[d / h][r / 64] >> (r % 64) & 1)) {
          ro.insert(d);
          total++;
        }
      }
    }
  reject.clear();
#ifdef LARGE_WINDOW
  cout << "Before rank-two exclusions, retained=" << total << endl;
  auto drop = [&](int b, int c, int d) {
    auto &r = allow[at(b, c)];
    if ((r.x[d / 64] >> (d % 64)) & 1) r.remove(d), total--;
  };
  for (u64 x : second_exclusions()) {
    int b = x % shift, c = (x / shift) % shift, d = x / shift / shift;
    assert(0 < b && b < c && c < d && d <= W);
    drop(b, c, d);
    drop(d - c, d - b, d);
  }
#endif
  cout << "allowed=" << total << " of " << (i64)W * (W - 1) * (W - 2) / 6
       << endl;
}
// Try the next offset subject to the prefix bound and all new quartets.
struct Search {
  int s[21], target = K;
  i64 nodes = 0;
  int depth = 0;
#ifdef FACTOR_WINDOW
  i64 dilated = 0;
  // The factor-count argument first divides out the common divisor of
  // the offsets. Its input step interval allows for this rescaling.
  bool primitive() const {
    int g = 0;
    for (int i = 1; i < target; i++) g = gcd(g, s[i]);
    return g == 1;
  }
#endif
  bool rec(Row V, int h) {
    nodes++;
    depth = max(depth, h);
#ifdef FACTOR_WINDOW
    if (h == target && !primitive()) {
      dilated++;
      return false;
    }
#endif
    if (h == target) return true;
    const int hi = V.limit(h, target - 1);
    for (int a = V.first(); a <= hi; a = V.first(a / 64)) {
      s[h] = a;
      V.remove(a);
      Row next = V;
      for (int i = 1; i < h; i++) {
        for (int j = 0; j < i; j++)
          next.adj(allow[at(s[i] - s[j], a - s[j])], s[j]);
      }
      if (rec(next, h + 1)) return true;
    }
    return false;
  }
#ifndef EARLY_WINDOW
  bool run(int b, int c) {
    s[0] = 0;
    s[1] = b;
    s[2] = c;
    return rec(allow[at(b, c)], 3);
  }
#endif
};
#ifdef EARLY_WINDOW
bool exclude() {
  const int last = spectral_window ? K : 21;
  for (int k = spectral_window ? 5 : K; k <= last; k++) {
    const int t = (k % 2 ? 3*k*k - 4*k + 1 : 3*k*k - 2*k) / 8;
    const int span = spectral_window ? (k < K ? t : W) : t - 1;
    assert(span <= W);
    Search S;
    S.s[0] = 0;
    S.target = k;
    Row V{};
    for (int i = 1; i <= span; i++) V.insert(i);
    if (S.rec(V, 1)) return false;
    cout << "k=" << k << " span=" << span << " excluded=1 nodes=" << S.nodes
         << " depth=" << S.depth << endl;
  }
  return true;
}
#else
bool exclude() {
  vector<pair<int, int>> pairs;
  for (int b = 1; b <= stride; b++)
    for (int c = b + 1; c <= 2 * stride; c++) pairs.emplace_back(b, c);
  atomic<bool> ok(true);
  i64 n = 0;
#ifdef FACTOR_WINDOW
  i64 dilated = 0;
#endif
  int depth = 0;
#pragma omp parallel
  {
    Search S;
#pragma omp for schedule(dynamic, 1)
    for (int z = 0; z < (int)pairs.size(); z++)
      if (ok) {
        auto [b, c] = pairs[z];
        if (S.run(b, c) && ok.exchange(false)) {
          cout << "survivor ";
          for (int j = 0; j < K; j++) cout << S.s[j] << " ";
          cout << endl;
        }
      }
#pragma omp critical
    {
      n += S.nodes;
      depth = max(depth, S.depth);
#ifdef FACTOR_WINDOW
      dilated += S.dilated;
#endif
    }
  }
#ifdef FACTOR_WINDOW
  cout << "Complete packets with a common divisor: " << dilated << endl;
#endif
  cout << "k=" << K << " span=" << W << " stride=" << stride
       << " excluded=" << ok << " nodes=" << n << " depth=" << depth << endl;
  return ok;
}
#endif
int main() {
  precompute();
  if (!exclude()) return EXIT_FAILURE;
#ifdef FACTOR_WINDOW
  cout << "Primitive packets only. ";
#endif
#if defined(SPECTRAL_WINDOW) || defined(RECORD_WINDOW)
  if (early_window) cout << "Checked record spans and the common 9-hit window" << endl;
  else cout << "Verified the anchored exclusion for K=22..248"
            << " with 8 | q, q != 24, q <= 2^4000" << endl;
#else
  cout << "Verified step range from " << low << " to 2^" << HEIGHT_BITS << endl;
#endif
  return EXIT_SUCCESS;
}

// Check the full finite step exclusion from scratch, without a cache.
// The build flags and the three calculations are described in rank-window.md.
#include "quartet.hpp"
#include <array>
#include <fstream>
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
  int count() const {
    int s = 0;
    for (auto u : x) s += __builtin_popcountll(u);
    return s;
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
// Test a subset first. A complete list must also pass the deferred tests.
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
// Having selected s[0],...,s[h-1], every possible next position
// lies in V. The two longer searches also impose a prefix bound.
#ifdef SPECTRAL_WINDOW
// Optional output for independent replay. Each record consists of the sorted
// offsets and the four offsets witnessing their exclusion, before normalization.
using Witness = array<int, K+4>;
vector<Witness> witnesses;
#endif
struct Search {
  int s[21], target = K;
#ifdef SPECTRAL_WINDOW
  Stats extra;
  i64 leaves = 0;
  bool finish() {
    leaves++;
    for (int l = K-1; l >= 3 && s[l] > cutoff; --l)
      for (int i = 0; i < l-2 && s[l]-s[i] > cutoff; ++i)
        for (int j = i+1; j < l-1; ++j)
          for (int k = j+1; k < l; ++k) {
            int b = s[j]-s[i], c = s[k]-s[i], d = s[l]-s[i];
            if (b+c > d) { int t = b; b = d-c; c = d-t; }
            // Since 2*cutoff > W, only primitive triples were deferred.
            if (b <= edge || gcd(b,gcd(c,d)) != 1) continue;
            if (forbidden(Quart(b,c,d),extra)) {
              Witness row;
              copy(s,s+K,row.begin());
              row[K] = s[i]; row[K+1] = s[j]; row[K+2] = s[k]; row[K+3] = s[l];
#pragma omp critical
              witnesses.push_back(row);
              return false;
            }
          }
    return true;
  }
#endif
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
#ifdef SPECTRAL_WINDOW
    if (h == target) return finish();
#else
    if (h == target) return true;
#endif
    int vn = V.count(), need = target - h;
    if (vn < need) return false;
    int hi = early_window ? W : h * stride;
    for (int a = V.first(); a <= hi && vn >= need;
         a = V.first(a / 64)) {
      s[h] = a;
      V.remove(a);
      vn--;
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
  const int last = spectral_window ? 13 : 21;
  for (int k = 13; k <= last; k++) {
    const int t = (k % 2 ? 3*k*k - 4*k + 1 : 3*k*k - 2*k) / 8;
    const int span = spectral_window ? W : t - 1;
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
#ifdef SPECTRAL_WINDOW
  static_assert(2*cutoff > W);
  Stats extra;
  i64 leaves = 0;
#endif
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
#ifdef SPECTRAL_WINDOW
      leaves += S.leaves;
      extra.add(S.extra);
#endif
      depth = max(depth, S.depth);
#ifdef FACTOR_WINDOW
      dilated += S.dilated;
#endif
    }
  }
#ifdef FACTOR_WINDOW
  cout << "Complete packets with a common divisor: " << dilated << endl;
#endif
#ifdef SPECTRAL_WINDOW
  cout << "Deferred tests on " << leaves << " complete lists" << endl;
  extra.show();
  if (ok && (extra.success != leaves || (i64)witnesses.size() != leaves)) return false;
#endif
  cout << "k=" << K << " span=" << W << " stride=" << stride
       << " excluded=" << ok << " nodes=" << n << " depth=" << depth << endl;
  return ok;
}
#endif
int main() {
  precompute();
  if (!exclude()) return EXIT_FAILURE;
#ifdef SPECTRAL_WINDOW
  if (const char *path = getenv("RUDIN_WITNESSES")) {
    sort(witnesses.begin(), witnesses.end());
    ofstream stream(path);
    for (const auto &row : witnesses)
      for (int i = 0; i < K+4; ++i) stream << row[i] << (i == K+3 ? '\n' : ' ');
    stream.close();
    if (!stream) return EXIT_FAILURE;
  }
#endif
#ifdef FACTOR_WINDOW
  cout << "Primitive packets only. ";
#endif
#if defined(SPECTRAL_WINDOW) || defined(RECORD_WINDOW)
  cout << "Verified the anchored exclusion for K=" << (early_window ? "13..21" : "22..248")
       << " with 8 | q, q != 24, q <= 2^4000" << endl;
#else
  cout << "Verified step range from " << low << " to 2^" << HEIGHT_BITS << endl;
#endif
  return EXIT_SUCCESS;
}

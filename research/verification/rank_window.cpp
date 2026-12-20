// Check the full finite step exclusion from scratch, without a cache.
// The build flags and the three calculations are described in rank-window.md.
#include "quartet.hpp"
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
      for (int b = 1; b < d; b++)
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
#ifdef RECORD_WINDOW
static_assert(early_window && HEIGHT_BITS == 4000);
// At the record boundary every survivor must be a benchmark or its reflection.
int benchmark(int k) {
  return (k % 2 ? 3*k*k - 4*k + 1 : 3*k*k - 2*k) / 8;
}
#endif
struct Search {
#ifdef RECORD_WINDOW
  int direct = 0, reflected = 0;
#endif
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
#ifdef RECORD_WINDOW
    if (h == target) {
      bool forward = true, backward = true;
      for (int i = 0; i < h; i++) {
        forward &= s[i] == benchmark(i+1);
        backward &= s[i] == benchmark(h) - benchmark(h-i);
      }
      if (forward == backward) {
        cerr << "Unexpected record survivor for k=" << h << endl;
        return true;
      }
      direct += forward;
      reflected += backward;
      // Continue past both known lists. No assumption about the step is used here.
      return false;
    }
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
  for (int k = 13; k <= 21; k++) {
    int t = (k % 2 ? 3*k*k - 4*k + 1 : 3*k*k - 2*k) / 8;
    assert(t - 1 <= W);
    Search S;
    S.s[0] = 0;
    S.target = k;
    Row V{};
#ifdef RECORD_WINDOW
    assert(t == benchmark(k) && t <= W);
    for (int i = 1; i <= t; i++) V.insert(i);
#else
    for (int i = 1; i < t; i++) V.insert(i);
#endif
    if (S.rec(V, 1)) return false;
#ifdef RECORD_WINDOW
    if (S.direct != 1 || S.reflected != 1) return false;
    cout << "direct=" << S.direct << " reflected=" << S.reflected << " ";
#endif
    cout << "k=" << k << " nodes=" << S.nodes << " depth=" << S.depth << endl;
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
#ifdef RECORD_WINDOW
  cout << "Only benchmark lists and their reflections, inclusive boundary. ";
#endif
  cout << "Verified step range from " << low << " to 2^" << HEIGHT_BITS << endl;
  return EXIT_SUCCESS;
}

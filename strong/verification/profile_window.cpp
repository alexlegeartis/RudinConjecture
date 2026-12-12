// Check strong Rudin for bounded lengths with no bound on the step.
// See ../notes/profile-window.pdf and ../notes/quartet-profile.md.
#include "quartet.hpp"
#include <array>

namespace profile {
constexpr int T(int k) {
  return k < 5 ? k - 1
               : ((k % 2 ? 3 * k * k - 4 * k + 1 : 3 * k * k - 2 * k) / 8);
}
constexpr int max_hits = 52, limit = T(max_hits);
static_assert(limit == 1001 && limit <= L);
constexpr int words = limit / 64 + 1;
constexpr int outside = 16, classes = 17;
int v2(i64 x) {
  assert(x != 0);
  return __builtin_ctzll((u64)x);
}
int val(int n, int p) {
  int r = 0;
  assert(n != 0);
  while (n % p == 0)
    n /= p, r++;
  return r;
}
// Codes 1+A+4B impose R=A+Bz (mod 4). Code 17 requires nonintegral R.
// Code 0 is no restriction. The inputs are offsets after translation.
int rule(int b, int c, int d) {
  int h = gcd(b, gcd(c, d));
  for (int p : factors[h])
    if (p > 3 && h % (p * p) == 0)
      return 0;
  int off = 0, pos[4] = {0, b / h, c / h, d / h};
  int odd = 0;
  for (int x : pos)
    odd += x & 1;
  if (odd == 1 || odd == 3)
    for (int j = 0; j < 4; j++)
      if ((pos[j] & 1) == (odd == 1)) {
        off = pos[j];
        swap(pos[0], pos[j]);
        break;
      }
  b = pos[1] - off;
  c = pos[2] - off;
  d = pos[3] - off;
  int S = b + c + d, U = 4 * (b * c + c * d + d * b) - S * S;
  i64 D = (i64)b * c * d, V = (i64)S * U - 8 * D;
  if (!U || !V)
    return 0;
  int gamma = v2(U), E = 3 + v2(V) - 2 * gamma;
  if (E < 3 || gamma > 2 + v2(D))
    return 0;
  int delta = 0, r[3] = {b, c, d}, s[3] = {c - d, d - b, b - c};
  for (int j = 0; j < 3; j++)
    for (int p : factors[gcd(r[j], s[j])]) {
      if (p == 2)
        continue;
      int alpha = val(r[j], p);
      if (alpha != val(s[j], p))
        return 0;
      delta += alpha * ((p * p - 1) / 8);
    }
  // Compute G/2^(3 gamma) mod 64 without forming U^3 at full size.
  assert(gamma <= 20);
  int u = posmod(U / (1LL << gamma), 64);
  int w = posmod(V / (1LL << (2 * gamma)), 64);
  int g = posmod(-u * u * u + posmod(32 * D / (1LL << gamma), 64) * w, 64);
  int a3 = u * u % 64, f4 = (a3 * g * g) % 64;
  assert(a3 % 8 == 1 && f4 % 16 == 1);
  int k = posmod((a3 - 1) / 8 - delta, 4);
  int f = posmod((f4 - 1) / 16 - 2 * delta, 4);
  if (E > 3)
    return (h % 2 && k % 2 && f % 2 == 0) ? 17 : 0;
  int rho = posmod(-w, 4);
  int A = posmod(h * (off - (k - f) * (rho + 2 * S)), 4);
  int B = posmod((i64)h * h * (2 * S * (k - f) - f), 4);
  return 1 + A + 4 * B;
}
bool permits(int code, int state) {
  if (!code)
    return true;
  if (state == outside || code == 17)
    return state == outside && code == 17;
  int z = state / 4, R = state % 4;
  return R == ((code - 1) % 4 + z * ((code - 1) / 4)) % 4;
}
int local(int state, int u) {
  if (state == outside)
    return outside;
  return 4 * (state / 4) + posmod(state - u, 4);
}
struct Row {
  u64 x[words];
  void insert(int a) { x[a / 64] |= 1ULL << (a % 64); }
  bool has(int a) const { return (x[a / 64] >> (a % 64)) & 1; }
  void remove(int a) { x[a / 64] &= ~(1ULL << (a % 64)); }
  int first(int j = 0) const {
    for (int b = j; b < words; b++)
      if (x[b])
        return b * 64 + __builtin_ctzll(x[b]);
    return limit + 1;
  }
  // Intersect with the set represented by r translated by t.
  void adj(const Row &r, int t) {
    int a = t / 64, h = t % 64;
    if (!h) {
      for (int i = a; i < words; i++)
        x[i] &= r.x[i - a];
    } else {
      x[a] &= r.x[0] << h;
      for (int i = a + 1; i < words; i++)
        x[i] &= (r.x[i - a] << h) | (r.x[i - a - 1] >> (64 - h));
    }
    for (int i = 0; i < a; i++)
      x[i] = 0;
  }
};
size_t idx(int b, int c, int d) {
  return (size_t)(d - 1) * (d - 2) * (d - 3) / 6 + (c - 1) * (c - 2) / 2 +
         (b - 1);
}
int at(int i, int j) { return (j - 1) * (j - 2) / 2 + i - 1; }
vector<unsigned char> table;
using Rows = array<Row, classes>;
vector<Rows> after, before;

void build(int bound) {
  assert(3 <= bound && bound <= limit);
  init();
  table.resize(idx(1, 2, bound + 1));
  Stats all;
#pragma omp parallel
  {
    Stats st;
#pragma omp for schedule(dynamic)
    for (int d = 3; d <= bound; d++) {
      for (int b = 1; b < d; b++)
        for (int c = b + 1; c <= d - b; c++) {
          if (gcd(b, gcd(c, d)) > 1)
            continue;
          Quart q(b, c, d);
          Selmer S;
          st.count++;
          if (!S.certify(q, st))
            continue;
          if (!S.saturated(q)) {
            st.satFail++;
            continue;
          }
          if (!oddTorsionExcluded(q)) {
            st.torsFail++;
            continue;
          }
          st.success++;
          // Each ordered triple of offsets belongs to just one shape.
          for (int h = 1; h * d <= bound; h++) {
            table[idx(h * b, h * c, h * d)] = rule(h * b, h * c, h * d);
            if (b + c < d)
              table[idx(h * (d - c), h * (d - b), h * d)] =
                  rule(h * (d - c), h * (d - b), h * d);
          }
        }
    }
#pragma omp critical
    all.add(st);
  }
  cout << "shapes=" << all.count
       << " rank and saturation certificates=" << all.success << endl;
  after.resize(at(1, bound + 1));
  before.resize(at(1, bound + 1));
  vector<vector<int>> states(18);
  for (int id = 0; id <= 17; id++)
    for (int z = 0; z < classes; z++)
      if (permits(id, z))
        states[id].push_back(z);
  i64 linear = 0, nonintegral = 0;
#pragma omp parallel for schedule(dynamic) reduction(+ : linear, nonintegral)
  for (int b = 1; b <= bound - 2; b++)
    for (int c = b + 1; c < bound; c++) {
      auto &last = after[at(b, c)];
      for (int d = c + 1; d <= bound; d++) {
        int id = table[idx(b, c, d)];
        if (id == 17)
          nonintegral++;
        else if (id)
          linear++;
        auto &middle = before[at(b, d)];
        for (int i : states[id]) {
          last[i].insert(d);
          middle[i].insert(c);
        }
      }
    }
  cout << "linear=" << linear << " nonintegral=" << nonintegral << " out of "
       << table.size() << endl;
}

// s[0],...,s[d-1] and the right endpoint end are selected.
// V contains the remaining possible positions strictly in between.
struct Search {
  int s[max_hits], target, end, parMax, state;
  i64 nodes = 0;
  int depth = 0;
  bool rec(Row V, int d) {
    nodes++;
    depth = max(depth, d + 1);
    int h = target - d - 1;
    int odd = end & 1;
    for (int i = 0; i < d; i++)
      odd += s[i] & 1;
    int even = d + 1 - odd;
    if (odd > parMax || even > parMax)
      return false;
    int n = 0, m = 0;
    for (auto v : V.x) {
      n += __builtin_popcountll(v);
      m += __builtin_popcountll(v & 0xaaaaaaaaaaaaaaaaULL);
    }
    if (n < h || odd + m < target - parMax || even + n - m < target - parMax)
      return false;
    int lo = s[d - 1] + 1, hi = end - T(h + 1);
    for (int j = 0; j <= d - 4; j++)
      lo = max(lo, s[j] + T(d - j + 1));
    for (int x = V.first(); x <= hi && n >= h; x = V.first(x / 64)) {
      V.remove(x);
      n--;
      if (x < lo)
        continue;
      s[d] = x;
      bool ok = true;
      for (int step : {2, 3}) {
        int count = 0;
        for (int i = d; i >= 0; i--)
          if ((x - s[i]) % step == 0 && step * T(++count) > x - s[i]) {
            ok = false;
            break;
          }
      }
      if (!ok)
        continue;
      if (h == 1) {
        if (odd + (x & 1) <= parMax && even + 1 - (x & 1) <= parMax)
          return true;
        continue;
      }
      Row next = V;
      for (int i = 0; i < d; i++) {
        int u = s[i], t = local(state, u);
        next.adj(before[at(x - u, end - u)][t], u);
        for (int j = i + 1; j < d; j++)
          next.adj(after[at(s[j] - u, x - u)][t], u);
      }
      if (rec(next, d + 1))
        return true;
    }
    return false;
  }
  bool run(int k, int M, int b, int i) {
    assert(k >= 5 && k <= max_hits && 0 < b && b < M && M <= limit);
    target = k;
    end = M;
    state = i;
    parMax = 0;
    while (2 * T(parMax + 1) <= M)
      parMax++;
    s[0] = 0;
    s[1] = b;
    return rec(before[at(b, M)][i], 2);
  }
};

bool exclude(int k) {
  vector<array<int, 3>> jobs;
  for (int M = T(k - 1) + 1; M < T(k); M++)
    for (int b = 1; b <= M - T(k - 1); b++)
      for (int i = 0; i < classes; i++)
        jobs.push_back({M, b, i});
  i64 nodes = 0;
  int depth = 0;
  atomic<bool> found(false);
#pragma omp parallel
  {
    Search S;
#pragma omp for schedule(dynamic)
    for (int j = 0; j < (int)jobs.size(); j++)
      if (!found) {
        auto [M, b, i] = jobs[j];
        if (S.run(k, M, b, i) && !found.exchange(true)) {
          cout << "survivor state=" << i;
          for (int r = 0; r < k - 1; r++)
            cout << " " << S.s[r];
          cout << " " << M << endl;
        }
      }
#pragma omp critical
    {
      nodes += S.nodes;
      depth = max(depth, S.depth);
    }
  }
  cout << "K=" << k << " jobs=" << jobs.size() << " prefixes=" << nodes
       << " depth=" << depth << " survivor=" << found << endl;
  return !found;
}

void controls(int bound) {
  i64 cases = 0, constrained = 0;
  for (int q = 24; q <= 2400; q += 24)
    for (int a = 1; a < min(128, q); a += 8) {
      if (gcd(a, q) > 1)
        continue;
      vector<int> v;
      int x = 1;
      for (int i = 0; i <= bound; i++) {
        while (x * x < a + q * i)
          x++;
        if (x * x == a + q * i)
          v.push_back(i);
      }
      int e = v2(q), state = outside;
      if ((a - 1) % (1 << e) == 0) {
        int R = posmod((1 - a) / (1 << e) * (q >> e), 4);
        state = 4 * (q / 8 % 4) + R;
      }
      for (int i : v)
        for (int j : v)
          if (j > i)
            for (int k : v)
              if (k > j)
                for (int l : v)
                  if (l > k) {
                    int id = table[idx(j - i, k - i, l - i)],
                        t = local(state, i);
                    assert(permits(id, t));
                    assert(after[at(j - i, k - i)][t].has(l - i));
                    assert(before[at(j - i, l - i)][t].has(k - i));
                    cases++;
                    if (id)
                      constrained++;
                  }
    }
  cout << "known quartets=" << cases << " with constraints=" << constrained
       << endl;
  for (int k = 13; k <= max_hits && T(k) <= bound; k++) {
    Search S;
    // 1+24n has state 12 and first gap 1.
    assert(S.run(k, T(k), 1, 12));
  }
}
} // namespace profile

#ifndef TEST_PROFILE
int main() {
  using namespace profile;
  build(limit);
  controls(limit);
  for (int k = 13; k <= max_hits; k++)
    if (!exclude(k))
      return EXIT_FAILURE;
  cout << "Verified lengths through " << limit + 1
       << " with no bound on the step" << endl;
}
#endif

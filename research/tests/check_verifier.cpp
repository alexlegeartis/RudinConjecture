// Small checks on the finite-step verifier. Use -DEARLY_WINDOW for the full
// small table, -DLARGE_WINDOW for selected rank-two witnesses, and add
// -DFACTOR_WINDOW for the larger height cutoff and the primitive list test.
#define main verifier_entry
#include "../verification/rank_window.cpp"
#undef main
#include <array>
#include <random>

static void check_multiplier_bound() {
  for (int num : {1, 2, 17, 103, 8191}) {
    for (int m = 1; m <= MAXM + 8; m += 2) {
      for (int side : {-1, 0, 1}) {
        int den = m * m * num + side;
        if (den <= 0) continue;
        int last = side < 0 ? m - 2 : m;
        int bound = multiplierBound(num, den);
        assert(last > MAXM ? bound > MAXM : bound == last);
        if (bound <= MAXM) {
          assert((i64)(bound + 2) * (bound + 2) * num > den);
        }
      }
    }
  }
}

// Direct Legendre table, character sum, and reduction of rational multiples.
// These tests do not use the cubic rescaling or the fast step-by-two loop.
static void local_checks() {
  std::mt19937 gen(78147);
  for (const Prime &r : tors) {
    int p = r.p;
    vector<int> squares(p, -1);
    for (int i = 1; i < p; i++) {
      squares[i * i % p] = 1;
      assert(i * r.inv[i] % p == 1);
    }
    squares[0] = 0;
    assert(squares == r.leg);
    for (int i = 0; i < 10; i++) {
      int a = gen() % p, b = gen() % p;
      if (!a || !b || a == b) continue;
      int direct = 0;
      for (int j = 0; j < p; j++)
        direct += squares[(i64)j * (j + a) * (j + b) % p];
      assert(direct == r.leg[a] * r.trace[b * r.inv[a] % p]);
    }
  }

  for (Quart c : {Quart(1, 2, 4), Quart(1, 2, 5), Quart(1, 3, 5)}) {
    for (int m = 1; m <= 22; m++) {
      auto a = multiple(m, c);
      assert(a.y * a.y == a.x * (a.x + c.u) * (a.x + c.v));
      for (const Prime &r : sieve) {
        const int p = r.p, u = c.u % p, v = c.v % p;
        if (!u || !v || u == v) continue;
        Prime::Point T{c.b * c.c % p, c.b * c.c * c.d % p}, R{-1, 0};
        for (int i = 0; i < m; i++) R = r.sum(R, T, u, v);
        auto reduce = [&](mpq_class z) {
          const int den = mpz_fdiv_ui(z.get_den_mpz_t(), p);
          return den ? int(mpz_fdiv_ui(z.get_num_mpz_t(), p) * r.inv[den] % p)
                     : -1;
        };
        assert(R.x == reduce(a.x));
        if (R.x >= 0) assert(R.y == reduce(a.y));
      }
    }
  }

  for (const Prime &r : sieve) {
    int p = r.p;
    for (int j = 0; j < 1024; j++) {
      int a = gen() % p, w = int(gen() % (2 * L + 1)) - L;
      int z = (1 + a * w) % p;
      if (z < 0) z += p;
      bool hit = false;
      for (int x = 0; x < p; x++) hit |= x * x % p == z;
      auto word = r.masks[a * SIEVEWORDS + (L + w) / 64];
      assert(hit == bool(word >> ((L + w) % 64) & 1));
    }
  }
}

#ifdef FACTOR_WINDOW
static void check_primitive() {
  // One of the three complete lists. It is also realized by 25+12n.
  constexpr int found[] = {0,    8,    42,   50,   100,  182,  198,
                           442,  600,  1178, 1428, 1608, 1848, 2212,
                           2322, 2492, 2668, 3102, 3232, 3298, 3500};
  static_assert(K == 21 && sizeof(found) == K * sizeof(int));
  Search s;
  for (int i = 0; i < K; ++i) {
    assert(found[i] <= i * stride);
    int a = 25 + 12 * found[i], x = 1;
    while (x * x < a) ++x;
    assert(a == x * x);
    s.s[i] = found[i];
  }
  assert(!s.rec(Row{}, K) && s.dilated == 1);
  for (int &a : s.s) a /= 2;
  assert(s.rec(Row{}, K) && s.dilated == 1);
  // Test the final comparison against trial divisibility, including cases
  // where the gcd only drops to one at the last position.
  std::mt19937 gen(105);
  for (int t = 0; t < 1000; ++t) {
    int scale = 1 + gen() % stride;
    for (int i = 1; i < K; ++i)
      s.s[i] = s.s[i - 1] + scale * (1 + gen() % (stride / scale));
    if (t % 2 && s.s[K - 1] < W) ++s.s[K - 1];
    bool primitive = true;
    for (int d = 2; d <= s.s[1]; ++d) {
      bool common = true;
      for (int i = 1; i < K; ++i) common &= s.s[i] % d == 0;
      if (common) primitive = false;
    }
    assert(s.rec(Row{}, K) == primitive);
  }
  cout << "Compared the final gcd filter with trial division." << endl;
}
#endif

#ifdef EARLY_WINDOW
static bool retained(int a, int b, int c, int d) {
  const Row &r = allow[at(b - a, c - a)];
  return r.x[(d - a) / 64] >> ((d - a) % 64) & 1;
}

static void known_progressions() {
  // For the early parameters, every quartet in any of these packets
  // has to survive at the lower step bound of two.
  int tested = 0;
  for (int q = 2; q <= 360; q++) {
    for (int a = 1; a <= 36; a++) {
      if (gcd(q, a) != 1) continue;
      vector<int> x;
      for (int i = 0; i <= W; i++) {
        int n = a + i * q, r = 0;
        while (r * r < n) r++;
        if (r * r == n) x.push_back(i);
      }
      if (x.size() < K) continue;
      for (int i : x)
        for (int j : x)
          if (i < j)
            for (int l : x)
              if (j < l)
                for (int m : x)
                  if (l < m) {
                    assert(retained(i, j, l, m));
                    tested++;
                  }
    }
  }
  assert(tested > 10000);
  cout << "Known small-step quartets retained: " << tested << endl;
}

static void compare_search() {
  // Check arbitrary translated row intersections, including word boundaries.
  std::mt19937 gen(144);
  for (int t = 0; t <= W; t++) {
    Row u{}, v{};
    for (int x = 0; x <= W; x++) {
      if (gen() % 3) u.insert(x);
      if (gen() % 3) v.insert(x);
    }
    Row w = u;
    w.adj(v, t);
    for (int x = 0; x <= W; x++) {
      assert((w.first(x / 64) == x) ==
             (bool(u.x[x / 64] >> (x % 64) & 1) && x >= t &&
              bool(v.x[(x - t) / 64] >> ((x - t) % 64) & 1)));
      w.remove(x);
    }
  }

  int successes = 0, failures = 0;
  for (int trial = 0; trial < 240; trial++) {
    Row v{};
    while (v.count() < 12) v.insert(1 + gen() % W);
    vector<int> x;
    for (int a = 1; a <= W; a++)
      if (v.x[a / 64] >> (a % 64) & 1) x.push_back(a);
    Search S;
    S.s[0] = 0;
    S.target = 5 + trial % 4;
    bool direct = false;
    for (int a = 1; a < (1 << 12) && !direct; a++) {
      if (1 + __builtin_popcount(a) != S.target) continue;
      vector<int> y{0};
      for (int j = 0; j < 12; j++)
        if (a >> j & 1) y.push_back(x[j]);
      direct = true;
      for (int d = 3; d < S.target && direct; d++)
        for (int c = 2; c < d && direct; c++)
          for (int b = 1; b < c && direct; b++)
            for (int i = 0; i < b && direct; i++)
              direct = retained(y[i], y[b], y[c], y[d]);
    }
    assert(S.rec(v, 1) == direct);
    direct ? successes++ : failures++;
  }
  assert(successes > 0 && failures > 0);
  cout << "Compared direct subsets with bit-set searches: " << successes
       << " positive, " << failures << " negative." << endl;
}
#else
static void two_tests() {
  // In the large-step range, these actual small-step quartets can be
  // excluded. Compare the rank-two search masks to a direct test of every
  // integer w in the entire interval, without filtering in batches.
  for (auto v : {array<int, 3>{12, 35, 70}, {51, 57, 77}, {40, 70, 77},
                 {2, 7, 92}}) {
    int b = v[0], c = v[1], d = v[2];
    Stats st;
    assert(forbidden2(b, c, d, 24, 1, st));
    int h = gcd(b, gcd(c, d));
    Quart q(b / h, c / h, d / h);
    Other P{24 * h, {1, 0, 0, 0}, h};
    for (int t = 0; t < 3; ++t) {
      int x = 1;
      while (x * x < 1 + 24 * v[t]) x++;
      assert(x * x == 1 + 24 * v[t]);
      P.x[t + 1] = x;
    }
    Lattice R;
    Selmer S;
    S.support(q);
    assert(R.init(q, S, P, st));
    for (int n = 0; n <= R.nn; n++) {
      for (int m = n ? -R.mm : 1; m <= R.mm; m++) {
        if ((m + n) % 2 == 0 || (n == 0 && m == 1) || (n == 1 && m == 0))
          continue;
        vector<pair<int, int>> conditions;
        for (int z = 0; z < MWPRIMES; z++) {
          const Prime &F = sieve[z];
          Good G(F, q, P);
          if (!G.usable || h % F.p == 0) continue;
          Pt U = G.add(G.mul(m >= 0 ? G.T : G.neg(G.T), abs(m)), G.mul(G.P, n));
          if (U.x < 0) continue;
          int coeff = posmod((U.x - G.T.x) * F.inv[h * G.T.y % F.p], F.p);
          conditions.emplace_back(z, coeff);
        }
        int count = 0;
        for (int w = -L; w <= L; w++) {
          bool ok = true;
          for (auto [z, coeff] : conditions) {
            const Prime &F = sieve[z];
            if (F.leg[posmod(1 + w * coeff, F.p)] < 0) {
              ok = false;
              break;
            }
          }
          if (ok) count++;
        }
        assert(count < K);
      }
    }
  }
  cout << "Exhausted rank-two offsets for four benchmark quartets." << endl;
}
#endif

int main() {
  check_multiplier_bound();
#ifdef FACTOR_WINDOW
  check_primitive();
#endif
#ifdef EARLY_WINDOW
  precompute();
  known_progressions();
  compare_search();
#else
  init();
  two_tests();
#endif
  local_checks();
  cout << "Verifier cross-checks passed." << endl;
}

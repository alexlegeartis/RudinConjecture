// Independent comparisons for the all-step verifier.
#define TEST_PROFILE
#include "../verification/profile_window.cpp"
#include "rational_point.hpp"
#include <random>

using namespace profile;

static bool matches(int code, int state, int offset) {
  if (code == 0)
    return true;
  if (code == 17)
    return state == 16;
  if (state == 16)
    return false;
  return (offset + (code - 1) % 4 + ((code - 1) / 4) * (state / 4)) % 4 ==
         state % 4;
}

// Use the rational group law to produce progressions. They may go in
// either direction. Check both orientations, including eligible dilations.
static void exact() {
  int tested = 0, scaled = 0, outside_count = 0, negative = 0;
  mt19937 gen(122);
  Stats st;
  for (int trial = 0; trial < 4000; trial++) {
    int d = 3 + gen() % (limit - 2), c = 2 + gen() % (d - 2),
        b = 1 + gen() % (c - 1);
    if (gcd(b, gcd(c, d)) != 1)
      continue;
    Quart Q(b, c, d);
    Selmer S;
    if (!S.certify(Q, st) || !oddTorsionExcluded(Q) || !S.saturated(Q))
      continue;
    for (int m : {3, 5, 7, 9, 17, 33}) {
      RPoint P = multiple(m, Q);
      mpq_class ratio = (P.x - b * c) / (mpz_class(b * c) * d);
      mpz_class a = ratio.get_den(), q = ratio.get_num();
      assert(q != 0);
      for (int i : {0, b, c, d}) {
        mpz_class A = a + i * q;
        assert(A > 0 && mpz_perfect_square_p(A.get_mpz_t()));
      }
      for (int h = 1; h * d <= limit; h++) {
        if (q % (8 * h) != 0)
          continue;
        for (int rev : {0, 1}) {
          int i = rev ? d - c : b, j = rev ? d - b : c;
          int code = rule(i * h, j * h, d * h);
          if (!code)
            continue;
          mpz_class a0 = a + rev * d * q, q0 = q / h;
          if (rev)
            q0 = -q0;
          int state = 16;
          mpq_class R = mpq_class(1 - a0) / q0;
          if (mpz_odd_p(R.get_den_mpz_t())) {
            int r = mpz_fdiv_ui(R.get_num_mpz_t(), 4) *
                    mpz_fdiv_ui(R.get_den_mpz_t(), 4) % 4;
            state = 4 * (mpz_fdiv_ui(q0.get_mpz_t(), 32) / 8) + r;
          }
          assert(matches(code, state, 0));
          tested++;
          if (h > 1)
            scaled++;
          if (state == 16)
            outside_count++;
          if (q0 < 0)
            negative++;
        }
      }
    }
  }
  assert(tested > 3000 && scaled > 100 && outside_count > 50 &&
         2 * negative == tested);
  cout << "Exact quartet checks=" << tested << " with dilation=" << scaled
       << " nonintegral=" << outside_count << endl;
}

static int span(int n) {
  if (n < 5)
    return n - 1;
  int i = 1;
  while (n) {
    if (gcd(i, 6) == 1)
      n--;
    i++;
  }
  return ((i - 1) * (i - 1) - 1) / 24;
}

// Test a fully specified selection, including its endpoint.
static bool direct(const vector<int> &x, int state) {
  int k = x.size();
  for (int p : {0, 1}) {
    int count = 0;
    for (int y : x)
      if (y % 2 == p)
        count++;
    if (2 * span(count) > x.back())
      return false;
  }
  for (int i = 0; i < k; i++)
    for (int j = i + 1; j < k; j++) {
      if (i == 0 && j == k - 1)
        continue;
      if (span(j - i + 1) > x[j] - x[i])
        return false;
      if (j == k - 1)
        continue;
      for (int d : {2, 3})
        if ((x[j] - x[i]) % d == 0) {
          int count = 0;
          for (int t = i; t <= j; t++)
            if ((x[t] - x[i]) % d == 0)
              count++;
          if (d * span(count) > x[j] - x[i])
            return false;
        }
    }
  for (int i = 0; i < k; i++)
    for (int j = i + 1; j < k; j++)
      for (int l = j + 1; l < k; l++)
        for (int r = l + 1; r < k; r++) {
          int code = table[idx(x[j] - x[i], x[l] - x[i], x[r] - x[i])];
          if (!matches(code, state, x[i]))
            return false;
        }
  return true;
}

static void subsets() {
  mt19937 gen(54745);
  int yes = 0, no = 0;
  for (int n = 1; n <= 52; n++)
    assert(T(n) == span(n));
  for (int trial = 0; trial < 680; trial++) {
    int k = 5 + gen() % 4;
    int b = 1 + gen() % 8;
    int d = span(k - 1) + gen() % 6;
    int end = b + d, state = trial % 17;
    Search S;
    bool ok = S.run(k, end, b, state), found = false;
    for (int mask = 0; mask < (1 << (d - 1)) && !found; mask++) {
      if (__builtin_popcount(mask) != k - 3)
        continue;
      vector<int> x{0, b};
      for (int i = 0; i < d - 1; i++)
        if (mask >> i & 1)
          x.push_back(b + 1 + i);
      x.push_back(end);
      found = direct(x, state);
    }
    assert(ok == found);
    if (ok) {
      vector<int> y(S.s, S.s + k - 1);
      y.push_back(end);
      assert(direct(y, state));
      yes++;
    } else
      no++;
  }
  assert(yes && no);
  cout << "Direct subset comparisons passed with " << yes << " positive and "
       << no << " negative." << endl;
}
static void rows() {
  mt19937 gen(7621);
  for (int w = 0; w <= limit; w++) {
    Row u{}, v{};
    for (int i = 0; i <= limit; i++) {
      if (gen() % 2)
        u.insert(i);
      if (gen() % 3)
        v.insert(i);
    }
    Row z = u;
    z.adj(v, w);
    for (int i = 0; i <= limit; i++) {
      assert(z.has(i) == (u.has(i) && i >= w && v.has(i - w)));
      assert((z.first() == i) == z.has(i));
      z.remove(i);
    }
  }
  for (int b = 1; b < 68; b++)
    for (int c = b + 1; c < 69; c++)
      for (int d = c + 1; d <= 69; d++) {
        int code = table[idx(b, c, d)];
        for (int t = 0; t < 17; t++)
          for (int i = 0; i < 4; i++) {
            assert(matches(code, t, i) == after[at(b, c)][local(t, i)].has(d));
            assert(matches(code, t, i) == before[at(b, d)][local(t, i)].has(c));
          }
      }
}

int main() {
  build(69);
  controls(69);
  rows();
  subsets();
  exact();
}

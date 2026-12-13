// Compare the rank tests with the existing profile search. This is
// independent of the two published-range targets in the Makefile.
#include "../../verification/rank_selection.hpp"
#include <fstream>
#include <map>
#include <set>
#include <tuple>
#include <unordered_map>
#define TEST_PROFILE
#ifdef STUDY_LONG
void sample_prefix(int k, int d, int state, int endpoint, const int *s);
#include "../../.build/profile_observed.cpp"
#else
#include "../../verification/profile_window.cpp"
#endif

namespace experiment {
using selection::Descent;
using selection::primitive;
using selection::Six;
using selection::tests;

std::vector<int> divisors[selection::limit + 1];
void init() {
  selection::init();
  for (int m = 1; m <= selection::limit; m++)
    for (int s = m; s <= selection::limit; s += m)
      divisors[s].push_back(m);
}

// Check all arithmetic subprogressions from one selected hit to another.
template <class T> bool elementary(const T &x, int d) {
  for (int i = 0; i < d; i++)
    for (int j = i + 3; j < d; j++) {
      int s = x[j] - x[i];
      for (int m : divisors[s]) {
        if (m >= profile::T(j - i + 1))
          break;
        int count = 2, g = s / m;
        for (int z = i + 1; z < j; z++)
          count += (x[z] - x[i]) % g == 0;
        if (profile::T(count) > m || (m == 3 && count == 4))
          return false;
      }
    }
  return true;
}

template <class T, class F> void quartets(const T &x, int d, F f) {
  for (int i = 0; i < d; i++)
    for (int j = i + 1; j < d; j++)
      for (int k = j + 1; k < d; k++)
        for (int l = k + 1; l < d; l++)
          f(x[i], x[j] - x[i], x[k] - x[i], x[l] - x[i]);
}

// Exactly the original, unrefined 17-state check on one set.
int states(const Six &x, int &rules) {
  int ok = (1 << profile::classes) - 1;
  rules = 0;
  quartets(x, 6, [&](int a, int b, int c, int d) {
    int id = profile::table[profile::idx(b, c, d)];
    if (!id)
      return;
    rules++;
    for (int z = 0; z < profile::classes; z++)
      if (!profile::permits(id, profile::local(z, a)))
        ok &= ~(1 << z);
  });
  return ok;
}

// In a first comparison use the review's elementary screen verbatim
// in mathematical content, including its span and gcd requirements.
bool preliminary(const Six &x) {
  if (x[5] < 12 || x != primitive(x))
    return false;
  for (int i = 0; i < 6; i++)
    for (int j = i + 1; j < 6; j++)
      if (binary_search(x.begin(), x.end(), 2 * x[j] - x[i]) &&
          binary_search(x.begin(), x.end(), 3 * x[j] - 2 * x[i]))
        return false;
  for (int j = 0; j < 6; j++) {
    int h = 0, base = x[j == 0];
    for (int i = 0; i < 6; i++)
      if (i != j)
        h = gcd(h, x[i] - base);
    if (x[5 - (j == 5)] - base < 7 * h)
      return false;
  }
  return true;
}

struct Counts {
  int raw = 0, elementary = 0, profile = 0, removed = 0, inactive = 0;
  void add() {
    cout << raw << " " << elementary << " " << profile << " " << removed << " "
         << inactive << endl;
  }
};
void short_sets() {
  int bound = 45;
  map<int, Counts> tallies;
  Counts all;
  for (int a = 1; a <= bound; a++)
    for (int b = a + 1; b <= bound; b++)
      for (int c = b + 1; c <= bound; c++)
        for (int d = c + 1; d <= bound; d++)
          for (int e = d + 1; e <= bound; e++) {
            Six x = {0, a, b, c, d, e};
            array<int, 3> residues{};
            for (int j : x)
              residues[j % 3]++;
            sort(residues.rbegin(), residues.rend());
            int key = residues[0] * 100 + residues[1] * 10 + residues[2];
            auto &t = tallies[key];
            t.raw++;
            if (!preliminary(x))
              continue;
            t.elementary++;
            all.elementary++;
            int rules;
            if (!states(x, rules))
              continue;
            t.profile++;
            all.profile++;
            if (tests(x) && Descent().rank_bound(x) <= 1) {
              t.removed++;
              all.removed++;
              t.inactive += !rules;
              all.inactive += !rules;
            }
          }
  cout << "Mod 3 type, total, preliminary passes, profile passes, rank "
          "exclusions, exclusions with no profile rule"
       << endl;
  for (auto &[key, t] : tallies) {
    cout << key << " ";
    t.add();
  }
  auto check = [&](int key, int raw, int early, int live, int excluded,
                   int blank) {
    Counts t = tallies[key];
    assert(t.raw == raw && t.elementary == early && t.profile == live);
    assert(t.removed == excluded && t.inactive == blank);
  };
  check(510, 46956, 42812, 440, 84, 0);
  check(411, 143325, 136971, 3025, 843, 8);
  cout << "All types, preliminary=" << all.elementary
       << " profile=" << all.profile << " exclusions=" << all.removed
       << " inactive=" << all.inactive << endl;
}

template <class T, class F> void sextuples(const T &x, int d, F f) {
  for (int i = 0; i < d; i++)
    for (int j = i + 1; j < d; j++)
      for (int k = j + 1; k < d; k++)
        for (int l = k + 1; l < d; l++)
          for (int r = l + 1; r < d; r++)
            for (int s = r + 1; s < d; s++)
              if (f(Six{x[i], x[j], x[k], x[l], x[r], x[s]}))
                return;
}

void controls() {
  Six example = {0, 7, 13, 22, 28, 35};
  Descent w;
  int rules;
  assert(w.rank_bound(example) == 1 && w.ncols == 18 && w.global.count == 13 &&
         tests(example) == 3);
  assert(states(example, rules) == (1 << profile::classes) - 1 && !rules);
  cout << "Example: " << w.ncols << " variables, " << w.global.count
       << " independent constraints" << endl;
  int old = 0, any = 0, dilated = 0, total = 0;
  vector<int> bench;
  for (int x = 1; x * x <= 2401; x++)
    if (gcd(x, 6) == 1)
      bench.push_back((x * x - 1) / 24);
  sextuples(bench, bench.size(), [&](Six x) {
    ++total;
    int t = tests(primitive(x));
    if (t & 2)
      ++old;
    if (t)
      ++any;
    assert(states(x, rules) & (1 << 12));
    for (int scale : {1, 2, 3, 5, 7, 11, 16}) {
      Six y = x;
      for (auto &k : y)
        k = scale * k + 53;
      y = primitive(y);
      assert(t == tests(y));
      if (t)
        assert(Descent().rank_bound(y) >= 2);
      if (scale != 1)
        ++dilated;
    }
    return false;
  });
  assert(old == 1224);
  cout << "Benchmark: " << total << " sextuples, " << old
       << " original tests at 3, " << any << " eligible, " << dilated
       << " translations and dilations" << endl;
  int known = 0, active = 0;
  for (int q = 24; q <= 2400; q += 24)
    for (int a = 1; a < 75; a += 8)
      if (gcd(a, q) == 1) {
        vector<int> n;
        for (int x = 1; x <= 200 && n.size() < 11; x++)
          if ((x * x - a) % q == 0)
            n.push_back((x * x - a) / q);
        sextuples(n, n.size(), [&](Six x) {
          ++known;
          x = primitive(x);
          if (tests(x)) {
            ++active;
            assert(Descent().rank_bound(x) >= 2);
          }
          return false;
        });
      }
  assert(known == 14818);
  cout << "Known configurations: " << known << " sextuples, " << active
       << " eligible" << endl;
}

#ifdef STUDY_LONG
constexpr int depths = 12;
struct Sample {
  array<short, depths> x{};
  int state;
};
struct Worker {
  long long visited[depths + 1]{};
  vector<Sample> samples;
  vector<Sample> survivors;
};
vector<Worker> workers;

// Tests on the primitive quartet may determine more than R modulo 4.
// Combine congruences of modulus four times the 2-part of the dilation.
bool scaled(const Sample &p, int d) {
  const auto &x = p.x;
  int residue = p.state % 4, mod = 4, step = p.state / 4;
  vector<pair<int, int>> deny;
  bool ok = true;
  quartets(x, d, [&](int a, int b, int c, int e) {
    if (!ok || ((b | c | e) & 1))
      return;
    int h = gcd(b, gcd(c, e));
    for (int prime : selection::factors[h])
      if (prime >= 5 && h % (prime * prime) == 0)
        return;
    int code = profile::table[profile::idx(b / h, c / h, e / h)];
    if (!code)
      return;
    if (p.state == profile::outside) {
      if (code != 17)
        ok = false;
      return;
    }
    int m = h & -h;
    if (code == 17) {
      deny.emplace_back(m, a % m);
    } else {
      int y = a + h * ((code - 1) % 4 + ((code - 1) / 4) * (step * h % 4));
      m *= 4;
      if ((y - residue) % min(m, mod))
        ok = false;
      if (m > mod) {
        mod = m;
        residue = y % m;
      }
    }
  });
  if (!ok || deny.empty())
    return ok;
  int top = mod;
  for (auto [m, z] : deny)
    top = max(m, top);
  for (int y = residue; y < top; y += mod)
    if (all_of(deny.begin(), deny.end(),
               [&](auto v) { return y % v.first != v.second; }))
      return true;
  return false;
}

uint64_t key(const Six &a) {
  uint64_t z = 0;
  for (int i = 1; i < 6; i++)
    z = (z << 11) + a[i];
  return z;
}
using Cache = unordered_map<uint64_t, bool>;
int flags(const Sample &p, int d, Cache &memo) {
  int result = 0;
  sextuples(p.x, d, [&](const Six &s) {
    Six a = primitive(s);
    int t = tests(a);
    if (!(t & ~result))
      return false;
    auto [it, inserted] = memo.try_emplace(key(a), false);
    if (inserted)
      it->second = Descent().rank_bound(a) <= 1;
    if (it->second)
      result |= t;
    return result == 7;
  });
  return result;
}

bool small_source(const Sample &p, int d) {
  for (auto [a, q] : {pair{1, 1}, pair{1, 3}, pair{25, 3}}) {
    bool hits = true;
    for (int i = 0; i < d; i++) {
      int y = a + q * p.x[i], x = 0;
      while (x * x < y)
        ++x;
      hits &= x * x == y;
    }
    if (hits)
      return true;
  }
  return false;
}

struct Totals {
  long long states = 0, sets = 0, two = 0, three = 0, new_three = 0, both = 0,
            all = 0, small = 0;
  void add(int f, int weight, bool generated) {
    states += weight;
    ++sets;
    two += !!(f & 1);
    three += !!(f & 2);
    new_three += !!(f & 4);
    both += !!(f & 3);
    all += !!f;
    small += generated;
  }
  void show(const char *description, int d) {
    cout << "depth=" << d << " " << description << " states=" << states
         << " sets=" << sets << " at2=" << two << " original3=" << three
         << " extra3=" << new_three << " at2_or_original3=" << both
         << " union=" << all << " small_survivors=" << small << endl;
  }
};

void study(const char *output) {
  static_assert(profile::max_hits == 60);
  workers.resize(omp_get_max_threads());
  Totals base[depths + 1], refined[depths + 1];
  long long capacity[depths + 1]{};
  for (int k : {52, 53, 55, 56, 60}) {
    profile::exclude(k);
    vector<Sample> samples;
    for (auto &w : workers) {
      samples.insert(samples.end(), w.samples.begin(), w.samples.end());
      w.samples.clear();
      for (int d = 8; d <= depths; d++) {
        capacity[d] += w.visited[d];
        w.visited[d] = 0;
      }
    }
    sort(samples.begin(), samples.end(), [](auto &a, auto &b) {
      return tie(a.x, a.state) < tie(b.x, b.state);
    });
    int n = samples.size();
#pragma omp parallel
    {
      Cache cache;
      Totals a[depths + 1], b[depths + 1];
#pragma omp for schedule(dynamic, 512)
      for (int i = 0; i < n; i++) {
        if (i && samples[i].x == samples[i - 1].x)
          continue;
        auto &p = samples[i];
        int d = depths;
        while (!p.x[d - 1])
          --d;
        assert(d >= 8);
        int count = 0, good = 0, states = 0;
        for (int j = i; j < n && samples[j].x == p.x; j++) {
          ++count;
          if (scaled(samples[j], d)) {
            ++good;
            states |= 1 << samples[j].state;
          }
        }
        if (cache.size() > 300000)
          cache.clear();
        int f = flags(p, d, cache);
        bool small = !f && small_source(p, d);
        a[d].add(f, count, small);
        if (good)
          b[d].add(f, good, small);
        if (d == 8 && good && !f)
          workers[omp_get_thread_num()].survivors.push_back({p.x, states});
      }
#pragma omp critical(study_totals)
      for (int d = 8; d <= depths; d++) {
        auto update = [](Totals &x, const Totals &y) {
          x.states += y.states;
          x.sets += y.sets;
          x.two += y.two;
          x.three += y.three;
          x.new_three += y.new_three;
          x.both += y.both;
          x.all += y.all;
          x.small += y.small;
        };
        update(base[d], a[d]);
        update(refined[d], b[d]);
      }
    }
  }
  for (int d = 8; d <= depths; d++)
    if (capacity[d]) {
      cout << "depth=" << d << " capacity=" << capacity[d] << endl;
      base[d].show("elementary", d);
      refined[d].show("scaled", d);
    }
  assert(capacity[8] == 9552811 && base[8].sets == 2620712 &&
         base[8].all == 2600219);
  assert(refined[8].sets == 53190 && refined[8].all == 50332);
  assert(capacity[9] == 283351 && base[9].sets == 48409 &&
         base[9].two == 48381 && base[9].small == 25);
  assert(refined[9].sets == 8 && refined[9].two == 8);
  assert(base[10].sets == 93 && base[10].two == 93 && !refined[10].sets);
  if (output) {
    map<array<short, depths>, int> survivors;
    for (auto &w : workers)
      for (auto &p : w.survivors)
        assert(survivors.emplace(p.x, p.state).second);
    assert(survivors.size() == 2858);
    ofstream out(output);
    for (auto &[x, mask] : survivors) {
      out << mask;
      for (int i = 0; i < 8; ++i)
        out << " " << x[i];
      out << "\n";
    }
    out.close();
    assert(out);
  }
}
#endif
} // namespace experiment

#ifdef STUDY_LONG
void sample_prefix(int k, int d, int state, int endpoint, const int *s) {
  using namespace experiment;
  assert(k >= 52 && d + 1 <= depths);
  auto &w = workers[omp_get_thread_num()];
  ++w.visited[d + 1];
  Sample p{};
  p.state = state;
  for (int i = 0; i < d; i++)
    p.x[i] = s[i];
  p.x[d] = endpoint;
  if (elementary(p.x, d + 1))
    w.samples.push_back(p);
}
#endif

int main(int argc, char **argv) {
  experiment::init();
#ifdef STUDY_LONG
  profile::build(profile::limit);
  assert(argc <= 2);
  experiment::study(argc == 2 ? argv[1] : nullptr);
#else
  assert(argc == 1);
  (void)argv;
  profile::build(100);
  experiment::controls();
  experiment::short_sets();
#endif
}

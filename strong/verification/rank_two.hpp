// Additional exclusions by a basis of a rank-two Mordell-Weil group.
// See the rank-two section of ../notes/rank-window.md.
#pragma once
#include "quartet.hpp"

struct Other {
  // The four roots for positions 0,b,c,d in the primitive shape.
  // x[i]^2 = x[0]^2 + offset*Q with Q = h*q0 for an auxiliary q0.
  i64 Q;
  int x[4], h;
};
struct Lattice {
  int r = 0, mm = 0, nn = 0;
  static constexpr int scale = 3 * 64;
  static int height(mpz_class x, mpz_class z, const Quart &q) {
    for (int j = 0; j < 3; j++) {
      mpz_class w = x * x - z * z * q.u * q.v;
      z = 4 * x * z * (x + q.u * z) * (x + q.v * z);
      x = w * w;
      if (x == 0 || z == 0) return 0;
      mpz_class g = gcd(x, z);
      x /= g;
      z /= g;
    }
    z *= q.v;
    return max(bits(x), bits(z)) - 1;
  }
  bool init(const Quart &q, const Selmer &S, const Other &P, Stats &st) {
    // Bound cancellation in the duplication formula, starting at doubles.
    // gap = u, v or v-u. Include the two largest valuations only when
    // at least one gap is divisible by p^2.
    u64 F = 1;
    for (int i = 1; i < S.k; i++) {
      int p = S.p[i], a = 0, b = 0;
      for (int g : {q.u, q.v, q.v - q.u}) {
        int e = 0;
        while (g % p == 0) g /= p, e++;
        if (e > a) {
          b = a;
          a = e;
        } else if (e > b)
          b = e;
      }
      if (a >= 2)
        for (int e = 0; e < a + b; e++) {
          F *= p;
          if (F > (u64)q.v * q.v) return false;
        }
    }
    mpz_class f = mpz_class((unsigned long)F) * q.v;
    int cd = 4 + 2 * bits(mpz_class((f - 1) / q.u));  // cap log2(vF/u)
    int lower = 3 * (bits(q.v) - 1) - cd;
    if (lower <= 0) return false;

    mpz_class bc = q.b * q.c, dd = bc * q.d;
    mpz_class A = mpz_class(P.x[0]) * P.x[0], Q = (long)P.Q;
    mpz_class xp = bc * A + dd * Q;
    mpz_class num = mpz_class(P.x[1]) * P.x[2] * P.x[3] - A * P.x[0];
    mpz_class xpT = num * num - ((q.u + q.v) * A + xp + bc * A) * Q * Q;
    if (xp <= 0 || xpT <= 0) return false;
    // xp/A and xpT/(A Q^2) are the x coordinates of P and P+T.
    int l1 = height(bc, 1, q), l2 = height(xp, A, q),
        l3 = height(xpT, A * Q * Q, q);
    if (!l1 || !l2 || !l3) return false;
    int a1 = 3 * l1 - cd, b1 = 3 * l1 + 7, a2 = 3 * l2 - cd, b2 = 3 * l2 + 7,
        a3 = 3 * l3 - cd, b3 = 3 * l3 + 7;
    if (a1 <= 0 || a2 <= 0) return false;
    int c = max(b1 + b2 - a3, b3 - a1 - a2);
    i64 det4 = (i64)4 * a1 * a2 - (i64)c * c;
    if (det4 <= 0) return false;
    // Index of T,(P-T)/2 and coefficient bounds in the basis T,P of
    // the smaller lattice. A large bound just fails to certify.
    while (r <= 31 && (i64)3 * (r + 1) * (r + 1) * lower * lower * scale * scale <=
                          144LL * b1 * b2)
      r++;
    if (!r || r > 31) return false;
    while (mm < 120 &&
           (i64)(mm + 1) * (mm + 1) * det4 <= 4LL * HEIGHT * scale * a2)
      mm++;
    while (nn < 120 &&
           (i64)(nn + 1) * (nn + 1) * det4 <= 4LL * HEIGHT * scale * a1)
      nn++;
    if (mm >= 120 || nn >= 120) return false;
    st.large = max(st.large, r);
    return true;
  }
};
using Pt = Prime::Point;
struct Good {
  int u, v, p;
  Pt T, P;
  const Prime &F;
  bool usable;
  Good(const Prime &F, const Quart &q, const Other &b)
      : u(q.u % F.p), v(q.v % F.p), p(F.p), F(F) {
    T.x = q.b * q.c % p;
    T.y = T.x * q.d % p;
    usable = (u && v && u != v && T.y && (b.x[0] % p));
    if (!usable) return;
    int z = F.inv[b.x[0] % p];
    P.x = posmod(T.x + (i64)T.y * (b.Q % p) * z * z, p);
    int y = T.y;
    for (int i = 1; i <= 3; i++) y = y * (b.x[i] % p) % p * z % p;
    P.y = y;
    assert((P.y * P.y - (i64)P.x * (P.x + u) * (P.x + v)) % p == 0);
  }
  Pt add(Pt a, Pt b) const { return F.sum(a, b, u, v); }
  Pt neg(Pt a) const { return {a.x, a.y ? p - a.y : 0}; }
  Pt mul(Pt a, int k) const {
    Pt R{-1, 0};
    while (k) {
      if (k & 1) R = add(R, a);
      k >>= 1;
      if (k) a = add(a, a);
    }
    return R;
  }
};
bool sat2(const Quart &q, const Other &P, int limit) {
  // Disprove P+T in 4E and P-T in 4E. For each odd prime l, track
  // P+jT for 0<=j<l in bits j, and T in bit l. A nonidentity
  // multiple by #E(F_p)/l proves nondivisibility of that point.
  bool plus = false, minus = false;
  u64 poss[32] = {};
  int open = 2;
  for (int l = 3; l <= limit; l += 2)
    if (factors[l].size() == 1 && factors[l][0] == l)
      poss[l] = (1ULL << (l + 1)) - 1, open++;
  for (auto &F : tors) {
    Good G(F, q, P);
    if (!G.usable) continue;
    const int p = F.p;
    int order = p + 1 + F.leg[G.u] * F.trace[G.v * F.inv[G.u] % p];
    if (order % 8 == 0 && (!plus || !minus)) {
      Pt A = G.mul(G.T, order / 8), B = G.mul(G.P, order / 8);
      if (!plus && G.add(A, B).x >= 0) plus = true, open--;
      if (!minus && G.add(G.neg(A), B).x >= 0) minus = true, open--;
    }
    for (int l = 3; l <= limit; l += 2)
      if (poss[l] && order % l == 0) {
        Pt A = G.mul(G.T, order / l), B = G.mul(G.P, order / l);
        if (A.x >= 0) poss[l] &= ~(1ULL << l);
        for (int j = 0; j < l; j++, B = G.add(B, A))
          if (B.x >= 0) poss[l] &= ~(1ULL << j);
        if (!poss[l]) open--;
      }
    if (open == 0) return true;
  }
  return false;
}
bool modular2(const Quart &q, const Other &P, const Lattice &lat) {
  static constexpr int blocksize = 12;
  int mm = lat.mm, nn = lat.nn;
  Pt MT[MWPRIMES][241], NP[MWPRIMES][121];
  int inv[MWPRIMES], base[MWPRIMES], id[MWPRIMES], k = 0;
  int u[MWPRIMES], v[MWPRIMES];
  for (int i = 0; i < MWPRIMES; i++) {
    const auto &F = sieve[i];
    Good G(F, q, P);
    if (!G.usable || P.h % F.p == 0) continue;
    id[k] = i;
    inv[k] = F.inv[P.h * G.T.y % F.p];
    base[k] = G.T.x;
    u[k] = G.u;
    v[k] = G.v;
    MT[k][mm] = NP[k][0] = {-1, 0};
    for (int j = 1; j <= mm; j++) {
      MT[k][mm + j] = G.add(MT[k][mm + j - 1], G.T);
      MT[k][mm - j] = G.neg(MT[k][mm + j]);
    }
    for (int j = 1; j <= nn; j++) NP[k][j] = G.add(NP[k][j - 1], G.P);
    k++;
  }
  if (k < blocksize) return false;

  for (int n = 0; n <= nn; n++) {
    for (int m = n ? -mm : 1; m <= mm; m++) {
      // Negation permits n>0 or n=0,m>0. T and P have small slopes.
      if ((m + n) % 2 == 0 || (m == 0 && n == 1) || (m == 1 && n == 0)) continue;
      u64 rem[SIEVEWORDS];
      const u64 *b[blocksize];
      bool good = false;
      for (int i = 0; i < k; i++) {
        auto &S = sieve[id[i]];
        Pt pt = S.sum(MT[i][mm + m], NP[i][n], u[i], v[i]);
        int val = pt.x < 0 ? 0 : posmod((pt.x - base[i]) * inv[i], S.p);
        const u64 *r = &S.masks[val * SIEVEWORDS];
        if (i < blocksize) {
          b[i] = r;
          if (i + 1 < blocksize) continue;
          for (int t = 0; t < SIEVEWORDS; t++)
            rem[t] = b[0][t] & b[1][t] & b[2][t] & b[3][t] & b[4][t] & b[5][t] &
                     b[6][t] & b[7][t] & b[8][t] & b[9][t] & b[10][t] &
                     b[11][t];
        } else {
          for (int t = 0; t < SIEVEWORDS; t++) rem[t] &= r[t];
        }
        int cnt = 0;
        for (int t = 0; t < SIEVEWORDS; t++)
          cnt += __builtin_popcountll(rem[t]);
        if (cnt < K) {
          good = true;
          break;
        }
      }
      if (!good) return false;
    }
  }
  return true;
}
bool forbidden2(int b, int c, int d, int step, int root, Stats &st) {
  int h = gcd(b, gcd(c, d));
  Quart q(b / h, c / h, d / h);
  Other P;
  P.h = h;
  P.Q = h * step;
  int j = 0;
  for (int x : {0, b, c, d}) {
    i64 v = (i64)root * root + (i64)x * step;
    int s = sqrt(v);
    // The integer square root is checked exactly.
    assert(v > 0 && s * (i64)s == v);
    P.x[j++] = s;
  }
  st.count++;
  Selmer S;
  if (!S.certify(q, st, 2)) return false;
  if (!oddTorsionExcluded(q, TORSIONP)) {
    st.torsFail++;
    return false;
  }
  Lattice lat;
  if (!lat.init(q, S, P, st) || !sat2(q, P, lat.r)) {
    st.satFail++;
    return false;
  }
  if (!modular2(q, P, lat)) {
    st.fail++;
    return false;
  }
  st.success++;
  return true;
}

struct Window {
  int start, q;
  vector<int> n;
};
// This list is a source of auxiliary points only. Omitting a point
// from it cannot justify dropping a quartet.
vector<Window> windows() {
  constexpr int qmax = 6000, width = 6000, required = 30;
  vector<Window> out;
  vector<int> first(qmax), last(qmax), next(qmax + 1);
  for (int q = 1; q <= qmax; q++) {
    if (q % 2 == 0 && q % 8 != 0) continue;
    fill(first.begin(), first.begin() + q, 0);
    for (int x = 1; x <= q; x++)
      if (gcd(x, q) == 1) {
        int i = (i64)x * x % q;
        if (!first[i])
          first[i] = x;
        else
          next[last[i]] = x;
        last[i] = x;
      }
    for (int i = 0; i < q; i++)
      if (first[i]) {
        next[last[i]] = first[i] + q;
        int x0 = first[i];
        vector<int> x;
        auto succ = [&](int a) {
          return next[(a - 1) % q + 1] + (a - 1) / q * q;
        };
        auto delta = [&](int a, int b) {
          return ((i64)b * b - (i64)a * a) / q;
        };
        // Consecutive positive roots in this residue class, up to a cutoff.
        int z = x0;
        for (int t = 0; t < 500; t++) {
          if (z > 50000) break;
          x.push_back(z);
          z = succ(z);
        }
        int hi = 0, far = 0;
        for (int a = 0; a < (int)x.size(); a++) {
          if (hi < a) hi = a;
          while (hi < (int)x.size() && delta(x[a], x[hi]) <= width) hi++;
          if (hi - a >= required) far = hi;
          if (far - a >= 4) {
            Window w{x[a], q, {}};
            for (int b = a; b < far; b++) w.n.push_back(delta(x[a], x[b]));
            out.push_back(std::move(w));
          }
        }
      }
  }
  return out;
}

constexpr u64 shift = 8192;
u64 code2(int b, int c, int d) { return b + shift * (c + shift * d); }
u64 keyrand(u64 x) {
  x += 0x9e3779b97f4a7c15ULL;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}
// Choose a deterministic sample of auxiliary quartets. Encode the
// *actual* differences, without dividing out the gcd or reflecting.
vector<u64> second_exclusions() {
  auto win = windows();
  cout << "Auxiliary lists=" << win.size() << endl;
  Stats all;
  vector<u64> res;
#pragma omp parallel
  {
    Stats st;
    vector<u64> xs;
#pragma omp for schedule(dynamic, 8)
    for (int a = 0; a < (int)win.size(); a++) {
      const auto &w = win[a];
      const auto &f = w.n;
      int k = f.size();
      for (int j = 2; j < k; j++) {
        int c = f[j];
        if (c >= W) break;
        for (int i = 1; i < j; i++) {
          int b = f[i];
          for (int l = j + 1; l < k && f[l] <= W; l++) {
            int d = f[l];
            if (d < 4 ||
                ((b > 300 || c > 800) && keyrand(code2(b, c, d)) % 20 != 0))
              continue;
            if (forbidden2(b, c, d, w.q, w.start, st))
              xs.push_back(code2(b, c, d));
          }
        }
      }
    }
#pragma omp critical
    {
      all.add(st);
      res.insert(res.end(), xs.begin(), xs.end());
    }
  }
  all.show(true);
  return res;
}

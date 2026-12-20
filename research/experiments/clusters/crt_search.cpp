#include <bits/stdc++.h>

using namespace std;
using ull = unsigned long long;
using u128 = __uint128_t;

string str128(u128 x) {
    if (!x) return "0";
    string s;
    while (x) {
        s += char('0' + x % 10);
        x /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}

long long egcd(long long a, long long b, long long& x, long long& y) {
    if (!b) {
        x = 1;
        y = 0;
        return a;
    }
    long long xx, yy, g = egcd(b, a % b, xx, yy);
    x = yy;
    y = xx - (a / b) * yy;
    return g;
}

ull inv(ull a, ull m) {
    long long x, y;
    egcd(a, m, x, y);
    return (x % (long long) m + m) % m;
}

struct Score {
    u128 n13;
    int cluster;
    ull span13, x13;
};

int main(int argc, char** argv) {
    int seconds = argc > 1 ? atoi(argv[1]) : 120;
    vector<int> mods = {8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31};
    mt19937_64 rng(8129837);
    auto start = chrono::steady_clock::now();
    long long totalevals = 0;
    for (int len = 6; len <= (int)mods.size(); len++) {
        ull q = 1;
        for (int i = 0; i < len; i++) q *= mods[i];
        vector<ull> rs{0};
        for (int i = 0; i < len; i++) {
            int p = mods[i];
            ull coef = (u128)(q / p) * inv((q / p) % p, p) % q;
            vector<ull> nr;
            vector<int> local = p == 8 ? vector<int>{1, 3, 5, 7} : vector<int>{1, p - 1};
            for (ull a : rs) for (int b : local) nr.push_back((a + (u128)coef * b) % q);
            rs.swap(nr);
        }
        ull h = sqrtl((long double) q);
        while ((u128)(h + 1) * (h + 1) <= q) h++;
        while ((u128)h * h > q) h--;
        vector<ull> v(2 * rs.size());
        u128 bestn = (u128)q * q;
        int bestcl = 0;
        ull bestu = 0;
        Score bestscore{};
        long long evals = 0;
        auto eval = [&](ull u, bool report) {
            evals++;
            totalevals++;
            for (int i = 0; i < (int)rs.size(); i++) v[i] = (u128)u * rs[i] % q;
            sort(v.begin(), v.begin() + rs.size());
            for (int i = 0; i < (int)rs.size(); i++) v[i + rs.size()] = v[i] + q;
            Score z{(u128)q * q, 0, 0, 0};
            int end = 0;
            for (int i = 0; i < (int)rs.size(); i++) {
                while (end < (int)v.size() && v[end] - v[i] <= h) end++;
                z.cluster = max(z.cluster, end - i);
                if (i + 12 < (int)v.size()) {
                    u128 n = ((u128)v[i + 12] * v[i + 12] - (u128)v[i] * v[i]) / q + 1;
                    if (n < z.n13) {
                        z.n13 = n;
                        z.x13 = v[i];
                        z.span13 = v[i + 12] - v[i];
                    }
                }
            }
            if (z.n13 < bestn || z.cluster > bestcl) {
                bestn = min(bestn, z.n13);
                bestcl = max(bestcl, z.cluster);
                bestu = u;
                bestscore = z;
                cout << "BEST q=" << q << " rootcount=" << rs.size() << " u=" << u << " N13=" << str128(z.n13)
                    << " x=" << z.x13 << " H=" << z.span13 << " sqrtcluster=" << z.cluster << " eval="
                    << evals << endl;
                if (z.cluster >= 5) {
                    int j = 0;
                    for (int i = 0; i < (int)rs.size(); i++) {
                        while (j < (int)v.size() && v[j] - v[i] <= h) j++;
                        if (j - i == z.cluster) {
                            cout << "CLUSTER a_mod_q=" << (ull)((u128)u * u % q) << " roots=";
                            for (int k = i; k < j; k++) cout << v[k] << ",";
                            cout << endl;
                            break;
                        }
                    }
                }
            }
            if (z.n13 <= 57) {
                cout << "STRONG_COUNTEREXAMPLE" << endl;
                exit(2);
            }
            return z;
        };
        int iters = 0;
        auto modstart = chrono::steady_clock::now();
        while (chrono::duration<double>(chrono::steady_clock::now() - modstart).count() < seconds / (mods.size() - 5)) {
            ull u;
            do {
                u = 1 + rng() % (q - 1);
            } while (gcd(u, q) != 1);
            Score cur = eval(u, true);
            for (int step = 0; step < 24; step++) {
                bool improved = false;
                vector<int> order(len);
                iota(order.begin(), order.end(), 0);
                shuffle(order.begin(), order.end(), rng);
                for (int ii : order) {
                    int p = mods[ii];
                    ull base = q / p;
                    ull chosen = u;
                    Score chosen_score = cur;
                    for (int d = 1; d < p; d++) {
                        ull un = (u + (u128)base * d) % q;
                        if (gcd(un, q) != 1) continue;
                        Score s = eval(un, false);
                        if (s.n13 < chosen_score.n13) {
                            chosen = un;
                            chosen_score = s;
                        }
                    }
                    if (chosen != u) {
                        u = chosen;
                        cur = chosen_score;
                        improved = true;
                    }
                }
                if (!improved) break;
            }
            iters++;
        }
        cout << "DONE q=" << q << " evals=" << evals << " restarts=" << iters << " best_N13="
            << str128(bestn) << " best_sqrtcluster=" << bestcl << endl;
    }
    cout << "TOTAL evals=" << totalevals << " seconds=" << chrono::duration<double>(chrono::steady_clock::now() - start).count()
        << endl;
}

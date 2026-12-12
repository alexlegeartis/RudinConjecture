#include <bits/stdc++.h>

using namespace std;
using ll = long long;
using u128 = __uint128_t;
using i128 = __int128_t;

ll egcd(ll a, ll b, ll& x, ll& y) {
    if (!b) {
        x = 1;
        y = 0;
        return a;
    }
    ll xx, yy, g = egcd(b, a % b, xx, yy);
    x = yy;
    y = xx - (a / b) * yy;
    return g;
}

ll inv(ll a, ll m) {
    ll x, y;
    egcd(a, m, x, y);
    return (x % m + m) % m;
}

ll mod(i128 a, ll m) {
    a %= m;
    if (a < 0) a += m;
    return a;
}

int q24(ll n) {
    ll m = sqrtl(24 * n - 23);
    while ((m + 1) * (m + 1) <= 24 * n - 23) m++;
    while (m * m > 24 * n - 23) m--;
    return (m + 1) / 6 + (m + 5) / 6;
}

int main(int argc, char** argv) {
    int seconds = argc > 1 ? atoi(argv[1]) : 300, maxc = argc > 2 ? atoi(argv[2]) : 100000, Nmax = argc > 3 ? atoi(argv[3]) : 1000;
    vector<int> spf(maxc + 1);
    for (int p = 2; p <= maxc; p++) if (!spf[p]) for (int i = p; i <= maxc; i += p) if (!spf[i]) spf[i] = p;
    mt19937_64 rng(6279134);
    auto start = chrono::steady_clock::now();
    long long trials = 0, divs = 0, evals = 0;
    double bestratio = 0;
    int bestm = 0;
    double tightbest = 0;
    map<int, pair<ll, vector<ll>>> bestN;
    while (chrono::duration<double>(chrono::steady_clock::now() - start).count() < seconds) {
        int c = 2 + rng() % (maxc - 1), b = 1 + rng() % (c - 1);
        if (gcd(b, c) != 1) continue;
        trials++;
        ll bx, cy;
        egcd(b, c, bx, cy);
        i128 s = -((i128)bx * b * b + (i128)cy * c * c);
        map<int, int> fac;
        for (int z : {b, c, c - b}) while (z > 1) {
            fac[spf[z]]++;
            z /= spf[z];
        }
        vector<pair<ll, int>> fact(fac.begin(), fac.end());
        vector<ll> ds{1};
        for (auto [p, e] : fact) {
            int sz = ds.size();
            ll pe = 1;
            for (int j = 1; j <= e; j++) {
                pe *= p;
                for (int k = 0; k < sz; k++) ds.push_back(ds[k] * pe);
            }
        }
        shuffle(ds.begin(), ds.end(), rng);
        for (ll Q : ds) {
            divs++;
            if (Q % 2 || Q < 1LL * c * c) continue;
            ll u = mod(s, Q);
            if (u == 0) u = Q;
            ll N = (i128)c * (c + u) / Q + 1;
            if (N < 7) continue;
            vector<ll> pf;
            ll tt = Q;
            for (auto [p, e] : fact) {
                ll pp = 1;
                while (tt % p == 0) {
                    pp *= p;
                    tt /= p;
                }
                if (pp > 1) pf.push_back(pp);
            }
            if (pf.size() < 3) continue;
            evals++;
            vector<ll> roots{0};
            for (ll pp : pf) {
                ll e = (u128)(Q / pp) * inv((Q / pp) % pp, pp) % Q;
                ll jump = mod(-(i128)u * e, Q);
                int sz = roots.size();
                for (int j = 0; j < sz; j++) roots.push_back((roots[j] + jump) % Q);
            }
            vector<ll> hit;
            for (ll d : roots) if (d <= c) hit.push_back(d);
            int m = hit.size();
            double tightness = double(Q) / c / c;
            if (m >= 4 && tightness > tightbest) {
                tightbest = tightness;
                sort(hit.begin(), hit.end());
                cout << "TIGHT4 ratio=" << setprecision(14) << tightness << " Q=" << Q << " u="
                    << u << " count=" << m << " offsets=";
                for (ll d : hit) cout << d << ",";
                cout << endl;
            }
            double ratio = m / sqrt((double) N);
            if (m >= 5 && ratio > bestratio) {
                bestratio = ratio;
                sort(hit.begin(), hit.end());
                cout << "RATIO " << setprecision(12) << ratio << " q=" << 4 * Q << " a_root=" << u
                    << " N=" << N << " count=" << m << " seed=" << b << "," << c << " offsets=";
                for (auto d : hit) cout << d << ",";
                cout << " trials=" << trials << " evaluations=" << evals << endl;
            }
            if (m > bestm) {
                bestm = m;
                sort(hit.begin(), hit.end());
                cout << "SQRT_CLUSTER q=" << 4 * Q << " u=" << u << " H=" << 2 * c << " N=" << N
                    << " count=" << m << " roots=";
                for (ll d : hit) cout << u + 2 * d << ",";
                cout << endl;
                cout << "MAXCOUNT " << m << " q=" << 4 * Q << " a_root=" << u << " N=" << N << " trial="
                    << trials << endl;
            }
            if (m >= 5 && (!bestN.count(m) || N < bestN[m].first)) {
                bestN[m] = {N, {4 * Q, u, b, c}};
            }
            if (m > q24(N)) {
                sort(hit.begin(), hit.end());
                cout << "COUNTEREXAMPLE q=" << 4 * Q << " a_root=" << u << " N=" << N << " count="
                    << m << " baseline=" << q24(N) << " offsets=";
                for (auto d : hit) cout << d << ",";
                cout << endl;
                return 2;
            }
        }
        if (trials % 100000 == 0) cout << "PROGRESS trials=" << trials << " divisors=" << divs
            << " evaluations=" << evals << " seconds=" << chrono::duration<double>(chrono::steady_clock::now() - start).count()
            << endl;
    }
    cout << "DONE trials=" << trials << " divisors=" << divs << " evaluations=" << evals
        << " seconds=" << chrono::duration<double>(chrono::steady_clock::now() - start).count()
        << endl;
    for (auto [m, nv] : bestN) {
        cout << "BESTN count=" << m << " N=" << nv.first;
        for (auto v : nv.second) cout << " " << v;
        cout << endl;
    }
}

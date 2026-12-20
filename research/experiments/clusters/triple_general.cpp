#include <bits/stdc++.h>

using namespace std;
using ll = long long;
using i128 = __int128_t;
using u128 = __uint128_t;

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

ll mod(i128 a, ll m) {
    a %= m;
    if (a < 0) a += m;
    return a;
}

ll inv(ll a, ll m) {
    ll x, y;
    egcd(a, m, x, y);
    return mod(x, m);
}

int q24(ll n) {
    ll m = sqrtl(24 * n - 23);
    while ((m + 1) * (m + 1) <= 24 * n - 23) m++;
    while (m * m > 24 * n - 23) m--;
    return (m + 1) / 6 + (m + 5) / 6;
}

int main(int argc, char** argv) {
    int secs = argc > 1 ? atoi(argv[1]) : 120, M = argc > 2 ? atoi(argv[2]) : 10000, Nlim = argc > 3 ? atoi(argv[3]) : 57;
    int spflim = (Nlim - 1) * M;
    vector<int> spf(spflim + 1);
    for (int p = 2; p <= spflim; p++) if (!spf[p]) for (int i = p; i <= spflim; i += p) if (!spf[i]) spf[i] = p;
    auto factors = [&](int z) {
        map<ll, int> f;
        while (z > 1) {
            f[spf[z]]++;
            z /= spf[z];
        }
        return f;
    };
    mt19937_64 rng(109237812);
    long long trials = 0, divs = 0, evals = 0;
    int best = 0;
    map<int, int> bestN;
    auto start = chrono::steady_clock::now();
    while (chrono::duration<double>(chrono::steady_clock::now() - start).count() < secs) {
        ll C = 2 + rng() % (M - 1), B = 1 + rng() % (C - 1);
        if (gcd(B, C) != 1) continue;
        ll g = 1 + rng() % ((Nlim - 1) * C);
        ll c = g * C, b = g * B;
        trials++;
        ll bx, cy;
        egcd(B, C, bx, cy);
        i128 s = -((i128)bx * B * B + (i128)cy * C * C);
        auto gf = factors(g);
        map<ll, int> f;
        for (int z : {(int)B, (int)C, (int)(C - B)}) for (auto [p, e] : factors(z)) if (!gf.count(p)) f[p] += e;
        for (auto [p, e] : gf) f[p] = e;
        vector<ll> ds{1};
        for (auto [p, e] : f) {
            int sz = ds.size();
            ll pe = 1;
            for (int j = 1; j <= e; j++) {
                pe *= p;
                for (int k = 0; k < sz; k++) ds.push_back(ds[k] * pe);
            }
        }
        for (ll Q : ds) {
            divs++;
            if (Q % 2 || Q < 25000 || (i128)Q * (Nlim - 1) < (i128)c * c) continue;
            ll R = 1;
            for (auto [p, e] : gf) {
                ll t = Q;
                while (t % p == 0) {
                    R *= p;
                    t /= p;
                }
            }
            ll S = Q / R;
            ll r = mod((i128)g * s, S);
            if (r == 0) r = S;
            ll ubound = (i128)(Nlim - 1) * Q / c - c;
            if (r > ubound) continue;
            vector<ll> pf;
            ll tt = Q;
            for (auto [p, e] : f) {
                ll pp = 1;
                while (tt % p == 0) {
                    pp *= p;
                    tt /= p;
                }
                if (pp > 1) pf.push_back(pp);
            }
            for (ll u = r; u <= ubound; u += S) {
                if (u % 2 == 0 || gcd(u, Q) != 1) continue;
                evals++;
                ll N = (i128)c * (c + u) / Q + 1;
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
                if (m > best || !bestN.count(m) || N < bestN[m]) {
                    best = max(best, m);
                    bestN[m] = N;
                    sort(hit.begin(), hit.end());
                    cout << "RECORD count=" << m << " q=" << 4 * Q << " u=" << u << " N=" << N << " B="
                        << B << " C=" << C << " g=" << g << " offsets=";
                    for (auto d : hit) cout << d << ",";
                    cout << " trials=" << trials << " evals=" << evals << endl;
                }
                if (N >= 7 && m > q24(N)) {
                    cout << "STRONG_COUNTEREXAMPLE" << endl;
                    return 2;
                }
            }
        }
        if (trials % 100000 == 0) cout << "PROGRESS trials=" << trials << " divisors=" << divs
            << " evals=" << evals << " seconds=" << chrono::duration<double>(chrono::steady_clock::now() - start).count()
            << endl;
    }
    cout << "DONE trials=" << trials << " divisors=" << divs << " evals=" << evals << " seconds="
        << chrono::duration<double>(chrono::steady_clock::now() - start).count() << endl;
}

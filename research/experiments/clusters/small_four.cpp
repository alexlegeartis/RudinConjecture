#include <bits/stdc++.h>

using namespace std;
using ll = long long;

ll eg(ll a, ll b, ll& x, ll& y) {
    if (!b) {
        x = 1;
        y = 0;
        return a;
    }
    ll xx, yy, g = eg(b, a % b, xx, yy);
    x = yy;
    y = xx - a / b * yy;
    return g;
}

int main() {
    for (ll c = 3; c <= 3000; c++) for (ll b = 2; b < c; b++) for (ll a = 1; a < b; a++) {
        if (gcd(gcd(a, b), c) != 1) continue;
        ll G = gcd(gcd(a * b * (b - a), a * c * (c - a)), b * c * (c - b));
        if (G <= c * c) continue;
        ll x, y, d = eg(a, b, x, y), z, w;
        eg(d, c, z, w);
        ll s = -((z * x * a * a + z * y * b * b) + w * c * c), u = (s % G + G) % G;
        if (u == 0) u = G;
        cout << "a,b,c=" << a << "," << b << "," << c << " G=" << G << " u=" << u << " q="
            << 4 * G << " roots=" << u << "," << u + 2 * a << "," << u + 2 * b << "," << u + 2 * c
            << " N=" << (c * c + u * c) / G + 1 << endl;
        return 0;
    }
}

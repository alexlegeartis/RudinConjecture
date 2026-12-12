#include <bits/stdc++.h>

using namespace std;

int q24(long long n) {
    long long m = sqrtl(24 * n - 23);
    while ((m + 1) * (m + 1) <= 24 * n - 23) ++m;
    while (m * m > 24 * n - 23) --m;
    return (m + 1) / 6 + (m + 5) / 6;
}

bool squarefree(long long g) {
    for (long long p = 2; p * p <= g; p++) if (g % p == 0) {
        g /= p;
        if (g % p == 0) return false;
    }
    return true;
}

int main() {
    const int nm = 10000;
    vector<int> b(nm + 1);
    for (int n = 1; n <= nm; n++) b[n] = q24(n);
    for (int q : {24, 120, 840, 9240, 120120, 2042040, 38798760}) {
        long long lim2 = 1LL * q * q + 1LL * q * (nm - 1), lim = sqrtl(lim2);
        while (lim * lim < lim2) lim++;
        vector<int> head(q, -1), prev(lim + 1, -1);
        long long pairs = 0, ties = 0;
        int bestmargin = -999;
        for (int k = 1; k <= lim; k++) {
            long long ksq = 1LL * k * k;
            int r = ksq % q;
            prev[k] = head[r];
            head[r] = k;
            int count = 1;
            for (int j = prev[k]; j != - 1; j = prev[j]) {
                long long n = (ksq - 1LL * j * j) / q + 1;
                if (n > nm) break;
                n = max(7LL, n);
                count++;
                pairs++;
                int margin = count - b[n];
                bestmargin = max(bestmargin, margin);
                if (margin > 0) {
                    cout << "COUNTEREXAMPLE q=" << q << " a=" << 1LL * j * j << " N=" << n << " count="
                        << count << " baseline=" << b[n] << endl;
                    return 1;
                }
                if (margin == 0) {
                    ties++;
                    if (n >= 8 && b[n] > b[n - 1] && squarefree(gcd(1LL * q, 1LL * j * j)) && !(q == 24 && j == 1)) {
                        cout << "SUPERSTRONG_CANDIDATE q=" << q << " a=" << 1LL * j * j << " N=" << n << " count="
                            << count << endl;
                        return 2;
                    }
                }
            }
        }
        cout << "q=" << q << " maxroot=" << lim << " pairs=" << pairs << " ties=" << ties
            << " bestmargin=" << bestmargin << " no_counterexamples" << endl;
    }
}

#include <bits/stdc++.h>

using namespace std;

long long q24(long long n) {
    long long m = sqrtl(24 * n - 23);
    while ((m + 1) * (m + 1) <= 24 * n - 23) ++m;
    while (m * m > 24 * n - 23) --m;
    return (m + 1) / 6 + (m + 5) / 6;
}

int main(int argc, char** argv) {
    int qmax = argc > 1 ? atoi(argv[1]) : 20000, mmax = argc > 2 ? atoi(argv[2]) : 20000, nmax = argc > 3 ? atoi(argv[3]) : 10000;
    vector<vector<int>> buckets(qmax + 1);
    vector<int> baseline(nmax + 1);
    for (int n = 1; n <= nmax; n++) baseline[n] = q24(n);
    long long tested = 0;
    int bestmargin = -999;
    vector<long long> best;
    long long ties = 0;
    for (int q = 1; q <= qmax; q++) {
        for (int r = 0; r < q; r++) buckets[r].clear();
        for (int k = 1; k <= mmax; k++) buckets[(long long) k * k % q].push_back(k);
        for (int r = 0; r < q; r++) {
            auto& v = buckets[r];
            int s = v.size();
            for (int i = 0; i < s; i++) {
                for (int j = i + 1; j < s; j++) {
                    long long n = ((long long) v[j] * v[j] - (long long) v[i] * v[i]) / q + 1;
                    if (n > nmax) break;
                    n = max(n, 7LL);
                    int count = j - i + 1, ref = baseline[n];
                    tested++;
                    int margin = count - ref;
                    if (margin > bestmargin) {
                        bestmargin = margin;
                        best = {q, (long long) v[i] * v[i], n, count, ref};
                    }
                    if (margin > 0) {
                        cout << "COUNTEREXAMPLE q " << q << " a " << (long long) v[i] * v[i] << " N " << n
                            << " count " << count << " baseline " << ref << endl;
                        return 1;
                    }
                    if (margin == 0 && n >= 53) ties++;
                }
            }
        }
        if (q % 1000 == 0) cerr << "q=" << q << " tested=" << tested << " ties53=" << ties
            << endl;
    }
    cout << "Completed q<=" << qmax << " roots<=" << mmax << " N<=" << nmax << " interval pairs="
        << tested << " bestmargin=" << bestmargin << " ties53=" << ties << " best=";
    for (auto b : best) cout << b << ",";
    cout << endl;
}

// Export only the local exclusions. The enumeration of lists is left to Lean.
#include "quartet.hpp"
#include <fstream>

int main(int argc, char** argv) {
  static_assert(W == 155 && K == 13 && spectral_window);
  assert(argc == 2);
  init();
  Stats stats;
  vector<char> reject((W+1)*(W+1)*(W+1), 0);
  for (int d = 3; d <= W; ++d)
    for (int b = 1; b < d; ++b)
      for (int c = b+1; c <= d-b; ++c)
        if (gcd(b,gcd(c,d)) == 1 && forbidden(Quart(b,c,d),stats))
          reject[(d*(W+1)+c)*(W+1)+b] = 1;
  stats.show();
  ofstream out(argv[1], ios::binary);
  out.write(reject.data(), reject.size());
  out.close();
  return out ? EXIT_SUCCESS : EXIT_FAILURE;
}

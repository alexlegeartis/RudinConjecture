# Historical searches

These programs preserve the November 20, 2026 experiments. The mathematical notes and the certificate checks do not depend on these searches. Coverage statements here have the original parameter restrictions. Older reports describe what was known at that date. See the [current research guide](../README.md) for the later results.

- [Fixed moduli](moduli/rudin_research_note.txt) explains the reduction to bounded first roots, exact scans, and limitations. The logs for [the interval scan](moduli/search_complete.log) and [selected smooth steps](moduli/smooth.log) are retained. The report gives the precise command lines. In particular the recorded run used a root cutoff of 24,495, **larger than the default**.
- [Cluster searches](clusters/SUMMARY.txt) records the inverse construction, CRT coordinate descent, and sample counts. Time-limited runs are exploratory. Candidate messages are prompts to verify the exact integers. Early small-length targets have since been settled.
- [The four-root example](clusters/small_four.cpp) is a quick deterministic test. It refutes a proposed upper bound of three roots in a critical interval. It does not violate Strong Rudin. The [lattice optimizer](../structure/crt/lattice_optimizer.py) gives a shorter realization of the same offsets.

The C++ files have been formatted for reading. The stored best length uses a 64-bit integer in three scans to avoid narrowing. These are exploratory GNU C++17 programs with fixed-width arithmetic. Recheck integer ranges before changing scales. From the repository root, run `make -C strong check-cpp` to check the sources without starting the searches.

To reproduce the small example, from this directory run

```sh
g++ -std=gnu++17 -O2 clusters/small_four.cpp -o /tmp/rudin-small-four
/tmp/rudin-small-four
```

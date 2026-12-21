# Opt-in adaptive replay for a terminal node of the 21-hit search

This is a single reached prefix `[0,101,102,303,404,498]` with 15 hits
remaining. It is **not** the full first-offset branch and does not prove
that the arithmetic rejections in the production table are sound.

The target uses the published span 2020, stride 101 and height cap 4274,
with the normalized cutoff and 69 supplemental shapes as in
`rank_window.cpp` at `b373bc8`. At this depth the largest feasible
reservation at position 11 is 586; there is then no available offset
499–585 at position 10. The terminal over-mask still has 767 possible
positions, so ordinary cardinality alone would not close it.

## Recorded data and structural check

`oracle.json.gz.b64` contains a bounded trace starting from the first
row for `[0,101,102]`, 2,127 new queries, and 755 witnessed eliminations.
The decoded JSON has 64,700 bytes and SHA-256
`ff51591ed4cd8d8e16707dc9961bc7849fc7413faecb9fe9fe1010f85e7c27b3`.
The saved fixture is checked without running the producer:

```sh
cd research/verification/adaptive_twentyone
python3 verify.py < oracle.json.gz.b64
```

The structural verifier checks the selected reserves, each witness
against the recorded bits and first row, and the exact grouped
projection. It does not independently prove that the C++ routine
answers the arithmetic question.

After building the Lean library, use:

```sh
cd lean
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true \
  -DmaxRecDepth=3000 -s 16384 -M 2400 \
  ../research/verification/AdaptiveTwentyone.lean
```

`actual_node_of_verified` proves the reference walk at the exact node
from 19 finite zero-mask comparisons and the live bits of the three
intermediate offsets. Lean also checks the terminal conservative mask
and zero next choices. The opt-in Lean replay was checked in under two
seconds with about 1.6 GiB peak memory.

## Regenerating the bounded trace

From this directory, optionally build the read-only query executable
and run the bounded producer in a disposable scratch directory:

```sh
g++ -std=c++17 -O2 -march=native -fopenmp -DSPECTRAL_WINDOW \
  -I .. query.cpp -o /tmp/rudin-adaptive-query -lgmpxx -lgmp
OMP_NUM_THREADS=1 OMP_THREAD_LIMIT=1 OMP_DYNAMIC=FALSE \
  timeout --kill-after=1s 20s python3 produce.py /tmp/rudin-adaptive-query
```

The producer reuses the pinned first-row mask and only requests new
normalized verdicts necessary for this path. It neither builds the
whole row table nor enumerates the whole first-offset branch. The tape
verifier, producer, and Lean replay are outside the default workflow.

set -eu
export LEAN_PATH=.
lean --version
lean -j1 -o OddChord.olean OddChord.lean
lean -j1 Floors.lean
lean -j1 Cases.lean
python3 -B compare.py

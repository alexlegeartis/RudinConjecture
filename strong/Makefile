PYTHON ?= python3
THREADS ?= 8
NOTES = strong-rudin rudin-determinant rudin-local-rank rudin-parity strong-reductions profile-window falsifiable-abc fourth-roots quartic weighted-signs
SCANS = $(wildcard experiments/*/*.cpp)
.PHONY: check check-core pdf check-cpp check-early check-window check-large check-wide check-verifier check-profile check-length check-length-small check-factor

check-core:
	$(PYTHON) notes/check_step.py
	$(PYTHON) tests/check_examples.py
	$(PYTHON) tests/check_pivot.py
	$(PYTHON) tests/check_window.py
	$(PYTHON) tests/check_roots.py
	$(PYTHON) tests/check_quartic.py

check: check-core
	$(PYTHON) tests/check_structure.py

check-profile:
	$(PYTHON) tests/check_digit.py
	$(PYTHON) tests/check_profile.py

check-length-small: check-profile
	@mkdir -p .build
	$(CXX) -O2 -std=c++17 -Wall -Wextra -fopenmp \
	    -fsanitize=undefined -fno-sanitize-recover=all \
	    tests/check_length.cpp -o .build/verify_length -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/verify_length

check-length: check-length-small
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp \
	    verification/profile_window.cpp -o .build/profile_window -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/profile_window

.PHONY: check-falsifiable
check-falsifiable: check-core check-early check-window

# Independent direct checks of arithmetic and bit sets on small examples.
check-verifier:
	@mkdir -p .build
	@set -e; for flag in EARLY_WINDOW LARGE_WINDOW; do \
		$(CXX) -O2 -std=c++17 -Wall -Wextra -fopenmp -D$$flag \
		    -fsanitize=undefined -fno-sanitize-recover=all \
		    tests/check_verifier.cpp -o .build/verify_$$flag -lgmpxx -lgmp; \
		OMP_NUM_THREADS=$(THREADS) .build/verify_$$flag; \
	done
	$(CXX) -O2 -std=c++17 -Wall -Wextra -fopenmp -DLARGE_WINDOW -DFACTOR_WINDOW \
	    -fsanitize=undefined -fno-sanitize-recover=all \
	    tests/check_verifier.cpp -o .build/verify_factor -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/verify_factor

# Direct check for 13 to 21 hits, using the published theorem through length 52.
check-early:
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp -DEARLY_WINDOW \
	    verification/rank_window.cpp -o .build/early_window -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/early_window

# The rank-one quartet calculation needs GMP and OpenMP. It rebuilds
# the full table and takes substantially longer than the scalar checks.
check-window:
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp \
	    verification/rank_window.cpp -o .build/rank_window -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/rank_window
	$(PYTHON) tests/check_window.py

# Independent full run for the larger calculation, including rank two.
check-large: check-core check-early
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp -DLARGE_WINDOW \
	    verification/rank_window.cpp -o .build/large_window -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/large_window

# Optional wider prefix range for the same arithmetic and step interval.
check-wide: check-core check-early
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp -DLARGE_WINDOW -DWIDE_WINDOW \
	    verification/rank_window.cpp -o .build/wide_window -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/wide_window

.PHONY: check-factor-early
check-factor-early:
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp -DEARLY_WINDOW -DEARLY_FACTOR \
	    verification/rank_window.cpp -o .build/early_factor -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/early_factor

check-factor: check-core check-factor-early
	$(PYTHON) tests/check_factor.py
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp -DLARGE_WINDOW -DFACTOR_WINDOW \
	    verification/rank_window.cpp -o .build/factor_window -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/factor_window

# Keep auxiliary files out of the directory containing the published PDFs.
pdf:
	@mkdir -p .build
	@set -e; cd notes; for stem in $(NOTES); do \
		echo "Building $$stem"; \
		SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 \
		latexmk -pdf -silent -interaction=nonstopmode -halt-on-error \
		    -outdir=../.build "$$stem.tex"; \
		if grep -E 'undefined references|undefined citations|LaTeX Warning: (Reference|Citation)|multiply defined' "../.build/$$stem.log"; then exit 1; fi; \
		cp "../.build/$$stem.pdf" "$$stem.pdf"; \
	done

# Syntax checks only. The historical searches can be expensive.
check-cpp:
	@set -e; for src in $(SCANS); do \
		echo "Checking $$src"; \
		$(CXX) -std=gnu++17 -fsyntax-only "$$src"; \
	done

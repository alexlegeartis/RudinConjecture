PYTHON ?= python3
THREADS ?= 8
NOTES = strong-rudin rudin-determinant rudin-local-rank rudin-parity strong-reductions profile-window conditional-rudin prime-profile collatz falsifiable-abc vf-descent cm-vf real-parameters fourth-roots quartic weighted-signs three-gaps rational-baker rank-points sparse-gaps rank-selection selmer-direction
NOTES += joint-descent second-descent small-primes prime-dichotomy
NOTES += division-fields complete-cycles typical-pairs independent-points affine-copies three-classes shifted-residues balanced-factors selmer-moments
SCANS = $(wildcard experiments/*/*.cpp)
.PHONY: check check-core pdf check-cpp check-early check-window check-large check-wide check-verifier check-profile check-conditional check-length check-length-small check-factor

check-core:
	$(PYTHON) notes/check_step.py
	$(PYTHON) tests/check_examples.py
	$(PYTHON) tests/check_pivot.py
	$(PYTHON) tests/check_window.py
	$(PYTHON) tests/check_roots.py
	$(PYTHON) tests/check_quartic.py
	$(PYTHON) tests/check_prime_profile.py
	$(PYTHON) tests/check_three_gaps.py
	$(PYTHON) tests/check_baker.py
	$(PYTHON) tests/check_rank_points.py
	$(PYTHON) tests/check_sparse_gaps.py
	$(PYTHON) tests/check_selection.py
	$(PYTHON) tests/check_direction.py
	$(PYTHON) tests/check_second_descent.py
	$(PYTHON) tests/check_small_primes.py
	$(PYTHON) tests/check_prime_dichotomy.py
	$(PYTHON) tests/check_division_fields.py
	$(PYTHON) tests/check_complete_cycles.py
	$(PYTHON) tests/check_typical_pairs.py
	$(PYTHON) tests/check_independent_points.py
	$(PYTHON) tests/check_affine_copies.py
	$(PYTHON) tests/check_three_classes.py
	$(PYTHON) tests/check_shifted_residues.py
	$(PYTHON) tests/check_balanced_factors.py
	$(PYTHON) tests/check_selmer_moments.py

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

check-conditional:
	$(PYTHON) tests/check_conditional.py

.PHONY: check-selection-small check-selection check-joint
check-selection-small:
	@mkdir -p .build
	$(PYTHON) tests/check_selection.py
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp \
	    -fsanitize=undefined -fno-sanitize-recover=all experiments/selection/study.cpp \
	    -o .build/selection -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/selection

# The prefix experiment observes a copy. The length verifier is unchanged.
check-selection: check-selection-small
	sed -e 's/max_hits = 52/max_hits = 60/' -e 's/limit == 1001/limit == 1335/' \
	    -e '/int lo = s\[d - 1\] + 1/i\    if (d >= 7) sample_prefix(target, d, state, end, s);' \
	    verification/profile_window.cpp > .build/profile_observed.cpp
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp \
	    -DSTUDY_LONG -Iverification experiments/selection/study.cpp \
	    -o .build/selection_prefixes -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/selection_prefixes .build/selection-survivors.txt

check-joint: check-selection
	$(PYTHON) tests/check_direction.py
	$(PYTHON) experiments/selection/joint.py --prefixes .build/selection-survivors.txt --jobs $(THREADS)

.PHONY: check-falsifiable check-rational-small check-rational
check-falsifiable: check-core check-early check-window

.PHONY: check-cm check-cm-small
check-cm-small:
	@mkdir -p .build
	$(PYTHON) tests/check_cm.py
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp \
	    -fsanitize=undefined -fno-sanitize-recover=all \
	    tests/check_cm.cpp -o .build/verify_cm
	OMP_NUM_THREADS=$(THREADS) .build/verify_cm

check-cm: check-cm-small
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp \
	    verification/cm.cpp -o .build/cm
	OMP_NUM_THREADS=$(THREADS) .build/cm 1073741824

check-rational-small:
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp \
	    -fsanitize=undefined -fno-sanitize-recover=all \
	    tests/check_rational.cpp -o .build/verify_rational -lgmp
	.build/verify_rational

check-rational: check-rational-small
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp \
	    verification/falsifiable.cpp -o .build/rational -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/rational 80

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

# The spectral preprint uses two windows and a common rule for quartets.
.PHONY: check-abscissae
check-abscissae:
	@mkdir -p .build
	@set -e; for flags in '-DEARLY_WINDOW -DRECORD_WINDOW' '-DSPECTRAL_WINDOW'; do \
	    $(CXX) -O2 -std=c++17 -Wall -Wextra -fopenmp $$flags \
	        -fsanitize=undefined -fno-sanitize-recover=all \
	        tests/check_verifier.cpp -o .build/verify_abscissae -lgmpxx -lgmp; \
	    .build/verify_abscissae; \
	done

.PHONY: check-spectral check-spectral-window check-spectral-full
check-spectral:
	$(PYTHON) notes/check_step.py
	$(PYTHON) tests/check_spectral.py

check-spectral-window:
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp -DSPECTRAL_WINDOW \
	    verification/rank_window.cpp -o .build/spectral_window -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/spectral_window

.PHONY: check-spectral-records
check-spectral-records:
	@mkdir -p .build
	$(CXX) -O3 -march=native -std=c++17 -Wall -Wextra -fopenmp -DEARLY_WINDOW \
	    -DRECORD_WINDOW verification/rank_window.cpp \
	    -o .build/spectral_records -lgmpxx -lgmp
	OMP_NUM_THREADS=$(THREADS) .build/spectral_records

check-spectral-full: check-spectral check-spectral-records check-spectral-window

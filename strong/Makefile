PYTHON ?= python3
NOTES = strong-rudin rudin-determinant rudin-local-rank rudin-parity
SCANS = $(wildcard experiments/*/*.cpp)
.PHONY: check check-core pdf check-cpp

check-core:
	$(PYTHON) notes/check_step.py
	$(PYTHON) tests/check_examples.py

check: check-core
	$(PYTHON) tests/check_structure.py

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

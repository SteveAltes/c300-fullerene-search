PYTHON ?= python3
CXX ?= g++
CXXFLAGS ?= -O3 -march=native -Wall -Wextra
COQC ?= coqc
COQCHK ?= coqchk
MODULES := Certificate Family Batch Reference MapProof Bound Link Invariants CageB CageC CageD Four Stress Rigidity Profiles Control Contrast

.PHONY: quick check formal test regen campaign data
quick: data
	$(PYTHON) tests.py

data:
	$(PYTHON) unpack.py

search: search.cpp
	$(CXX) $(CXXFLAGS) -std=c++17 -UNDEBUG $< -o $@

search_scalar: search.cpp
	$(CXX) -O3 -std=c++17 -Wall -Wextra -DSCALAR -UNDEBUG $< -o $@

%.vo: %.v
	$(COQC) $<

Family.vo MapProof.vo Reference.vo CageB.vo CageC.vo CageD.vo Control.vo: Certificate.vo
Bound.vo: Certificate.vo MapProof.vo Reference.vo
Invariants.vo: Certificate.vo MapProof.vo
Four.vo Profiles.vo Rigidity.vo: Certificate.vo MapProof.vo Invariants.vo Reference.vo CageB.vo CageC.vo CageD.vo
Contrast.vo: Certificate.vo Family.vo Batch.vo Invariants.vo Profiles.vo Control.vo
Batch.vo: Certificate.vo Family.vo
Link.vo: Certificate.vo Family.vo Batch.vo Reference.vo
Stress.vo: Certificate.vo Family.vo Reference.vo

formal: $(addsuffix .vo,$(MODULES))
	$(COQCHK) -bytecode-compiler yes -o $(MODULES)

test: search search_scalar data
	$(PYTHON) tests.py --scanners

regen: search data
	$(PYTHON) tests.py --regen

check: formal test regen

campaign: search data
	$(PYTHON) campaign.py --root scratch --out replay
	diff -r results/search replay

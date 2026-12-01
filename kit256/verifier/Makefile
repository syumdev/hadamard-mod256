# General modular Hadamard checker: H H^T == n I (mod M) for any +-1 matrix and any M.
PY       ?= python3
CXX      ?= c++
CXXFLAGS ?= -std=c++20 -O3 -Wall -Wextra -pthread

.PHONY: build test test-big
build: build/mhcheck
build/mhcheck: mhcheck.cpp
	mkdir -p build
	$(CXX) $(CXXFLAGS) -o $@ $<
test: build
	$(PY) tests/run_tests.py
	$(PY) -O tests/run_tests.py
test-big: build
	$(PY) tests/run_tests.py --big

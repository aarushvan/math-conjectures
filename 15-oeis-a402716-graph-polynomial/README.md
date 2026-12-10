# OEIS A402716

The conjecture holds for every order. [PROOF.md](PROOF.md) gives a computer-assisted proof, with the finite checks implemented in [verify_a402716.py](verify_a402716.py). The proof independently establishes the previously reported values. [OEIS A402716](https://oeis.org/A402716)

The main reduction chooses a minimum connected dominating set and replaces all edges outside its induced core by one pendant edge per outside vertex. Alternating differences show that this operation cannot increase the number of nonzero polynomial terms. A core vertex without an assigned leaf then separates branches of size at least two. If all core vertices have assigned leaves, maximal independent sets count enough supported subsets to compare with a clique construction.

## Reproduce the verification

Run with Python 3.8 or later and no third-party dependencies.

```sh
python3 verify_a402716.py
```

The verifier checks 97,094 finite numerical pair inequalities, ten small cases of cores with leaves, and three small cut partitions. It also computes all nonzero coefficients of balanced optimal witnesses for orders 1 through 20 by direct multiplication in the idempotent ring and independently by Boolean-lattice Möbius inversion. The coefficient maps agree. The verified minima for orders 17 through 20 are 299, 363, 427, and 491.

## Counterexample search

[search_a402716.cpp](search_a402716.cpp) contains the exploratory edge-toggle search and an exhaustive connected-core search. The edge-toggle search updates the alternating counts only on subsets containing both endpoints of the modified edge. It found balanced clique witnesses and no improvements for orders 17 through 20. The exhaustive search tested connected cores of orders two through nine and all qualifying leaf allocations for total orders 2 through 50. It found no improvements. The search is separate from the finite checks used in the proof.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic search_a402716.cpp -o search_a402716
./search_a402716 17 80 4000 402716
./search_a402716 18 60 4000 402717
./search_a402716 19 45 3000 402718
./search_a402716 20 35 3000 402719
./search_a402716 cores 9 2 50
```

# Ascending probe order is not a complete static mask design

The auxiliary claim tested is that changing only the depth-3
probe ordering to ascending prime order still gives each root in
K=53 a certificate from the first 72 dependent masks, after erasures
and with cutoff 1499. The exact modified run certified
4,656,577 of 4,656,613 roots, leaving **36**. The first missed root
was 116,351,235; its squared degree is not a counterexample to
the conjecture. Direct re-elimination on the surviving rows
found nuisance rank 238 and augmented rank 240 even at this root.
The erased probes in that ascending panel were
174907, 175891, 176419 and 180811. Thus even the full ascending
panel can work where the stored basis masks alone do not.
One may combine them to annul erased coordinates or directly
re-eliminate.

To reproduce the exact failed coverage count from this PR:
~~~
sed 's/return a.step!=b.step ? a.step>b.step : a.p<b.p;/return a.p<b.p;/' \
  Yamamura/Research/check_packed_q3.cpp > /tmp/ascending.cpp
g++ -O3 -std=c++17 -fopenmp /tmp/ascending.cpp -o /tmp/ascending
OMP_NUM_THREADS=1 /tmp/ascending 53 53 1499
~~~
Exit status 1 is expected because this variant did not cover every
root. To replay row rank at the given first miss, sort the probe
list by prime rather than descending erasure-step in the Python
checker, and include 116351235 among the K=53 sample roots.
The successful shipped ordering instead prioritizes a larger exact
erasure step, and the exact whole-block run has no misses.

# Packed exact certificates for sixteen further strict third quartiles

Refs #610 (complete earlier blocks), #608 (support projection),
and #613 (singular masked probes).

## Exact finite claim

Let $N=2^K$ and $n=s^2$ with $s$ odd and
$3N/2\le n<7N/4$. For every $K=53,\ldots,68$, the computation
certifies a prime **above 1499** with odd valuation in the actual
rational discriminant of $F_n$. This is all **2,866,724,938**
eligible degrees, not just prime roots or a density fraction.
For each root, the two genuine disjoint cyclotomic packets have
valuation-parity rank two after deleting all primes through 1499.
At least two primes above 1499 participate in that rank, but only
one is guaranteed to be odd in the full product. The exact identities
of those primes are not needed for this certificate and are not claimed.

The upper block alone contains 842,937,017 odd roots, from
21,040,956,675 through 22,726,830,707 inclusive. The checker uses
128-bit arithmetic for squared degrees and power-pocket bounds,
so the portion exceeding a 64-bit degree is not truncated.
Together with #610, the full strict-Q3 odd-square ledger now
covers all blocks $K=26,\ldots,68$ (cutoff 499 in the earlier
blocks, 1499 in this extension).

## Resultant columns

Let $L=\operatorname{lcm}(1,\ldots,n)$ and
$S_m(X)=(X^m-1)/(X-1)$. The nested actual packets are
$A=\operatorname{Res}(S_s,LF_n)$ and
$J=\operatorname{Res}(S_n,LF_n)$. The corresponding disjoint
packets are $A,J/A$ since $S_s$ divides $S_n$. The change of
basis is triangular and invertible over $\mathbb F_2$. Both
integer norms are positive (by conjugate pairing and the
nonzero probes); both are odd because $LF_n$ reduces at 2 to
a monomial, while $S_m(0)=1$. The derivative is $S_n$ and the
leading coefficient of $F_n$ is $1/n$, so the real sign is
positive and
$$
 \operatorname{disc}(F_n)=nJ/L^{\,n-1}.
$$
The factor between this and $J$ is a square.

For each block choose probes $p\equiv3\bmod8$ so that
$$
 7N/4<3p^3,\qquad 2p^3\le3N/2,\qquad 7N/4<p^4.
$$
These inequalities give a common Band-2 depth-3 pocket.
The leading scaled harmonic polynomial is
$(X+X^2/2)^{p^3}$. Its zeros are $0$ and $r=-2$.
For each odd $m=s$ or $s^2$, the character of the actual
integer resultant modulo $p$ is that of
$S_m(r)=(1-r^m)/3$ whenever this residue is nonzero;
the leading factor and the normalization difference are
squares. A selected row is **erased** whenever $d\mid s^2$,
where $d=\operatorname{ord}_p(-2)$. This covers the vanishing
of either geometric residue, including the cases that would
invalidate a direct all-row sign computation.

## Mask certificates and periodic packing

A nondiagnostic prime at most 1499 contributes a Legendre
column to the probes. For each block build a linear dependence
among rows of these nuisance characters whenever a new probe
is dependent, giving 72 dual masks after 238 nuisance pivots.
Each mask is verified to annihilate every one of the 238
odd primes at most 1499. For any root use a mask only if none
of its rows were erased. A surviving mask of odd total bit for
$A$, $J$ or $A J$ proves that that squareclass has nonzero
valuation parity outside the nuisance set. Since these are
the three nonzero combinations over $\mathbb F_2$, a witness
for each certifies rank two and the claimed result for $J$.
The masks can differ for the three combinations and can
differ between roots.

Each probe stores character bits for $S_s(r), S_{s^2}(r)$
and the erasure bit as three periodic streams of length $d$
over consecutive odd roots. Packing 64 roots into a machine
word lets a dual mask combine character streams by XOR and
erase any lane with an OR of the singularity streams.
End padding is masked off. There is no assumption of
independence or randomness among probes, nor any lower bound
on the order beyond its exact computation.

Prime sieving, trial division of accepted probes, factorizations
of the order bound, and modular order checks are exact.
For additional checks the C++ replay uses direct modular
powers and a new rank calculation on the actual nonsingular
rows at deterministic sample locations. The separate Python
replay regenerates the probe pools, uses direct exponentiation,
opposite-pivot rank elimination, and independent modular
polynomial resultants. It deliberately includes roots with
an erased row. Twelve dense source-resultant controls include
singular and nonsingular depth-3 cases.

## Run and proof boundary

~~~
g++ -O3 -std=c++17 -fopenmp Yamamura/Research/check_packed_q3.cpp -o /tmp/packed-q3
OMP_NUM_THREADS=8 /tmp/packed-q3 53 68 1499
python3 Yamamura/Research/check_packed_q3_replay.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

A failed or interrupted sweep is not a certificate. The run
returns success only when every queried lane passes each of
the three combination checks. The Lean verifier checks the
outside-support argument, the three-mask independence implication,
the Boolean erasure logic and exact interval arithmetic. It
does not kernel-verify the full C++ sweep or connect the
fixed Galois endpoint. The remaining obligation is to replace
the finite cutoff on $K$ with a pointwise proof for all roots.

Observed with GCC 14.2.0: all 2,866,724,938 passed; 787,176
successful degrees had at least one singular row in the selected
pool. The entire sweep took 107.71 s and 361,952 KiB peak.
The independent Python 3.12.16 / SymPy 1.14 / FLINT 0.9.0
replay took 12.46 s and 62,908 KiB: 144 direct rank checks
including 80 forced-erasure examples, 1,152 independent small
resultants and 12 dense source controls. Lean/Mathlib 4.36
ordinary verification passed: 4,200 jobs, both replays, eight
tests, audit and 4 direct / 2,879 transitive research imports.

Probe ordering is a certificate design choice: [an ascending
probe control](../failures/ascending-packed-masks.md) left 36
roots in the first block uncertified by its stored masks.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PackedQ3` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,200 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PackedQ3` compiles under Lean 4.36 and is kernel-checked: three-mask independence forcing rank two beyond the cutoff, erasure Boolean logic, and exact interval counts behind the sixteen-block certificate. Registered as graph node `packed-q3-erasure-input`. The exhaustive bit-packed sweep itself is external exact computation and remains unformalized.

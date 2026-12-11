# All odd squares in 27 consecutive strict third quartiles

## Exact scope

For every odd integer $s$ and $K\in\{26,\ldots,52\}$ such that
$3\cdot 2^{K-1}\le s^2<7\cdot 2^{K-2}$, the exact computation
certifies a prime **greater than 499** of odd valuation in
$\operatorname{disc}(F_{s^2})$. This is all **11,241,088 degrees**
in those portions of the dyadic blocks, not just their prime squares
or a density estimate. In fact, the two genuine disjoint packets
indexed by conductors dividing $s$ and by the remaining divisors of
$s^2$ have independent valuation parity after deleting primes at
most 499. At least two distinct outside primes participate in this
pair; they need not both have odd valuation in the full discriminant.
The prime identities are not asserted here.

The first eligible root is 10,035. At $K=52$ the inclusive integral
bounds are $82,191,239$ and $88,776,682$, of which only odd roots
are taken; that last block has 3,292,722 cases. This extends the
$K=25$ complete-block ledger in #606 with an additional prime-support
bound. See also the projection principle in #608.

## Genuine resultants and the probe

Write $n=s^2$, $L=\operatorname{lcm}(1,\ldots,n)$ and
$S_m=(X^m-1)/(X-1)$. The two cumulative positive integers are
$A=\operatorname{Res}(S_s,L F_n)$ and
$B=\operatorname{Res}(S_n,L F_n)$. Since $S_s\mid S_n$, the two
disjoint packets are $A$ and $B/A$; the basis change on parity is
invertible. Positivity follows from conjugate pairing of the
nonidentity roots of odd order and nonvanishing follows from the
probes below. Because $F_n'=S_n$, $n$ is an odd square, the
discriminant sign is positive and $\operatorname{disc}(F_n)$
differs from $B$ by multiplication by a positive rational square
(specifically $n/L^{n-1}$).

For each block take the first 128 primes $p=2d+1$ with $d$ an odd
prime, $d\equiv1\bmod4$, and $p$ in the verified common interval
$7\cdot 2^{K-2}/3<p\le3\cdot2^{K-2}$. The code takes the first
$d\equiv1\bmod4$ strictly above the integer part of $7\cdot2^K/24$.
It explicitly checks that $p^2>7\cdot2^{K-2}$ and $d>s$.
Thus $2p\le n<3p$, $p^2>n$, and the reduction of $pF_n$ modulo
$p$ is $(X+X^2/2)^p$. At $m=s,s^2$ evaluating $S_m$ at $0,-2$
gives the angular symbol of $S_m(-2)=(1-(-2)^m)/3$; the factor
$2^{1-m}$ and the unit $L/p$ to the $(m-1)$st power are squares.
Since $p\equiv3\bmod8$, $-2$ is a square. Its order is the prime
$d$ (it is not $1$); $d>s$ implies $d$ divides neither $s$ nor
$s^2$. Consequently both actual resultants are prime to every
probe, and no singular angular terms were silently discarded.

From each positive integral resultant, take the vector of
quadratic-character bits over that block's 128 probes. This
vector is the sum, over the prime divisors of the resultant,
of their own character vectors weighted by valuation parity.
The vector of 2 is absent from the projection because both
resultants are odd: the reduction of $L F_n$ modulo 2 is the
single monomial at the unique multiple of the greatest power
of 2 not exceeding $n$; the resultant of that monomial with
$S_m$ is one. Positivity removes the sign column. Every odd
prime at most 499 was included in the nuisance span; 3 has
zero column because safe primes in this pocket satisfy
$p\equiv11\bmod12$. The observed nuisance rank is 93 in
every block. For every tested $s$, the actual $A,B$ columns
raise it to 95, so every nonzero combination survives outside
the nuisance span. Hence the two valuation columns restricted
to primes above 499 are independent. In particular the $B$
column is nonzero there, proving the stated finite claim.

## Reproduction

From the repository root, with assertions enabled:
~~~
g++ -O3 -std=c++17 -fopenmp Yamamura/Research/check_complete_q3.cpp -o /tmp/q3-check
OMP_NUM_THREADS=8 /tmp/q3-check 26 52 499
python3 Yamamura/Research/check_complete_q3_replay.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

The C++ checker uses an exact sieve and trial division up to
the candidate square root for every accepted $p,d$. Modular
strong probable-prime tests are rejection filters only; their
success is not used as evidence of primality. Integer square
roots are corrected by exact bounds. Per row, at step $s\mapsto
s+2$, update $r^s$ by $r^2=4$, $r^{s^2}$ by $r^{4(s+1)}$, and
the latter multiplier by $r^8=256$, where $r=-2$. Each chunk
restarts with direct powers, and its endpoints are checked
with separate direct powers and Euler's criterion for every
detector. Sampled rows also use independent row elimination.
An interrupted process is not a coverage result; the executable
returns success only when all requested degrees have full
rank, in addition to the other assertions.

The separate Python checker (SymPy 1.14) recalculates panels
independently, uses no exponent recurrence and replays Euler
characters and row rank for all 401 roots of $K=26$ and five roots
in each of the remaining 26 blocks. It also checks six dense
source resultant controls, including a singular control not
admitted to the main panel. It reproduces the $K=26$ rolling
digest c98859f934d56e0b. The digest checks consistency, not
primality or rank in place of the exhaustive run.

Lean checks the two exponent recurrences, the outside-support
and distinct-coordinate arguments for finite dual witnesses,
the safe-prime mod-12 implication and the numeric interval
count. It does not certify the C++ sweep or connect the final
Galois-group target. The first residual goal is to replace
the finite upper bound on $K$ with a pointwise non-square
prime selector for every fixed allowable root.

Observed totals: 11,241,088 full witnesses and 11,241,088 rank-two
witnesses. The K=52 rolling digest is baa87bb89fcbb3e3.
GCC 14.2.0 exhaustive replay: 82.00 s, 124,532 KiB peak.
Python 3.12.16/SymPy 1.14.0 independent replay: 4.58 s, 58,340 KiB
peak. Lean/Mathlib 4.36 ordinary verifier: 4,200 build jobs,
two kernel replays, 6 direct/2,886 transitive research imports,
eight Python tests and audit. The verifier still reports the target
open; strict --require-result was not applicable.

## Lean verification status

`Yamamura.Research.CompleteQ3` compiles under Lean 4.36 and is kernel-checked: negative-support coordinate extraction, two distinct parity-participating coordinates from rank two, modular exponent recurrences, safe-prime congruence, and the exact root counts behind the 27-block certificate. Registered as graph node `complete-q3-finite-rank-input`. The exhaustive sweep itself is external exact computation and remains unformalized.

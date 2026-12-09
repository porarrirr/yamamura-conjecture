# A degree-adaptive prime-square sieve and density-one theorem

Refs #1 and #2; exploration, mathematical research. This complements #14,
whose prime density concerns fixed-base square towers rather than density
among all integer degrees. Candidate prose proof; the unique-multiple arithmetic input is Lean verified, while the resultant and sieve arguments are not.
No change to target, graph or active route.

## 1. Exact local square-class lemma

Let n>1, n=1 mod 4, p an odd prime, and Q=p^e for e>=1 with
Q<=n<2Q. In Z_(p)[X] put A=Q F_n and G=1+X+...+X^(n-1)=F_n'.
Since p>=3, Q is the largest p-power <=n. The only index k<=n
with v_p(k)=e is k=Q, so A reduces exactly to X^Q over F_p.
The underlying singleton statement for positive multiples of Q in [1,n] is
kernel-checked in `Yamamura.Research.PowerBandMultiples`; the coefficient
reduction itself remains unformalized.
The monic G has constant term 1. Consequently
R=Res(G,A)=Res(G,X^Q)=1 mod p (the equality is modulo p; sign is
positive because n-1 is even). This argument works even when G
has repeated roots modulo p. Thus R is a p-adic unit congruent to
1 and is a square in Q_p by Hensel's lemma.
The discriminant identity is
disc(F_n)=n Q^(-(n-1)) R,
with the sign positive since n=1 mod 4. The middle factor is a
rational square. Therefore disc(F_n) and n have exactly the same
class in Q_p^*/Q_p^{*2}. In particular, if n=p^a d, p not
dividing d, either odd a or Legendre(d/p)=-1 certifies nonsquareness.
This is the leading-digit-one specialization of the compressed
formula in #2, not a new general resultant identity.

## 2. Quantitative density-one conclusion

**Theorem candidate.** The number E(X) of integers 1<n<=X for
which the published alternating-group containment and the
local criteria above do not already imply Gal(F_n)=S_n is
O(sqrt(X) log X), where we use the published nonsquare result
for n not congruent to 1 mod 4. In particular the conjecture
holds for a set of degrees of natural density one (using the
published containment). No unproved hypothesis is required.

Proof. Work first on I=[N,4N/3] and take the set P of odd primes
with sqrt(2N/3)<p<=sqrt(N). Every p in P has p^2<=n<2p^2
for every integer n in I. Write K=|P|. The ordinary prime
number theorem implies K asymptotic to
2(1-sqrt(2/3)) sqrt(N)/log(N); hence K >> sqrt(N)/log N.

Write chi_p(n)=(n/p), including value zero, and S(n)=sum_{p in P}
chi_p(n). For any n=1 mod 4 that survives all these tests,
chi_p(n) must be 1 whenever p does not divide n. When p divides
n, a surviving n must have even p-adic valuation; since n<2p^2,
the only such case is n=p^2. Thus at most one summand vanishes,
and S(n)>=K-1. This includes actual squares, which always survive
this particular criterion. We may sum the upper bound over all
integers in I, dropping the congruence restriction.

For distinct p,q in P, chi_p chi_q is a primitive nonprincipal
Dirichlet character modulo pq. The Pólya–Vinogradov inequality
gives an absolute uniform bound for any integer interval:
|sum_{n in I} chi_p(n)chi_q(n)| << sqrt(pq) log(pq)
<< sqrt(N) log N.
The diagonal sum of chi_p(n)^2 is at most |I|. Expanding the square,
sum_{n in I} S(n)^2 <= K|I| + O(K^2 sqrt(N) log N).
For sufficiently large N, K>=2, so if E_I counts the surviving
degrees, E_I (K-1)^2 is at most the left hand side.
Therefore E_I << N/K + sqrt(N) log N << sqrt(N) log N.

Cover the positive axis by consecutive geometric intervals
[N_j,4N_j/3], N_j=(4/3)^j, and intersect the last with [1,X].
The resulting sum of sqrt(N_j) log N_j is O(sqrt(X) log X);
bounded initial intervals contribute O(1). This establishes the
asserted natural-density result, with the published conclusions
for other residue classes and n=1. The only external analytic
inputs are the classical PNT and Pólya–Vinogradov bound, in
addition to the published Galois containment.

The main published reference is Cullinan–Gajek-Leonard,
INTEGERS 25 (2025), #A39, equations (1),(2), Theorem 1 and
introduction, https://math.colgate.edu/~integers/z39/z39.pdf.
This is not a claim of priority in the literature.

## 3. Implications and limitations

For each fixed positive squarefree d>1, all sufficiently large
n=d t^2 with n=1 mod 4 satisfy the conjecture. Indeed the
quadratic character (d/p) is nonprincipal on the primes outside
2d (quadratic reciprocity). By the PNT in fixed arithmetic
progressions, there is a prime in (sqrt(n/2),sqrt(n)] where
(d/p)=-1 for all sufficiently large n. Such a p cannot divide
t: if p divides t then n>=d p^2>=2p^2, contrary to the interval
condition. The local lemma now applies.

Conditionally on GRH for Dirichlet L-functions, the same conclusion
holds uniformly for all sufficiently large nonsquare n. For the
primitive quadratic character of squarefree d, conductor <=4n,
the standard GRH explicit-formula estimate for the prime-weighted
character sum up to x is O(sqrt(x) log^2(4nx)). Comparing the
two endpoints x=sqrt(n),sqrt(n/2) with the ordinary PNT, the
error O(n^(1/4) log^2 n) is o(sqrt(n)), so there must be a
nonresidue prime in this interval. This is a conditional
corollary only, not used for the unconditional density bound.

For square n the leading-digit-one criterion is intrinsically
incapable of proving nonsquareness at any of these primes.
Thus the remaining global task is not just improving the
constant in the density bound. A genuinely different witness
is needed for square degrees, and the unconditional non-square
exception bound is not a proof that there are no exceptions.
The fixed-prime obstructions in #5–#9 and #14 remain relevant.

## 4. Exact computation

Run:
  python3 Yamamura/Research/prime_square_density_sieve.py --limit 10000000
  python3 Yamamura/Research/prime_square_density_sieve.py --check
  python3 Yamamura/Research/prime_square_density_completion.py --limit 10000000
  python3 Yamamura/Research/prime_square_density_completion.py --check

Python 3.13.5 / SymPy 1.14.0. Executed the primary scan and
independent full-degree checks plus the separate fallback and
square scan components in the container (the combined completion
entry point was assembled from these components).

For 5<=n<=10^7, n=1 mod 4:
- 2,498,419 nonsquares and 1,580 squares.
- 2,497,556 nonsquares witnessed by the prime-square block sieve.
- 863 nonsquares missed, largest 226389; 5,041,277 prime trials,
  including negative square controls. Runtime 4.23s, peak RSS
  95,892 KiB for the primary scan.
- All 863 misses witnessed by an odd prime p with n/2<p<=n
  via the same lemma with Q=p. Largest fallback witness 113233
  for n=226389. No missing nonsquare.
- All 1,580 squares witnessed by independent compressed resultant
  implementation of #2, largest witness prime 73; no missing
  squares. Runtime 2.50s, peak RSS 96,016 KiB.
- 31 independently computed full-degree modular resultants for
  p<=13, n<=150 match the leading-digit-one formula, including
  13 nonsquare witnesses.
- 140 independent full-degree modular resultant comparisons at
  n=9,25,...,225 and odd primes <=73 match the square witness
  classification, including singular cases (zero is not treated
  as evidence).

Thus all 2,499,999 degrees n=1 mod 4 in [5,10^7] have a witness;
the published theorem for other congruences and the trivial n=1
case imply the conjecture in that finite range. This is finite
computational evidence conditional on the classical resultant and
Galois reductions, not a Lean-certified range theorem.

## 5. Handoff

Lean v4.36.0 / Mathlib and standard repo checks NOT RUN: lean,
lake, elan absent, git ls-remote failed DNS. No formal claim.
First unresolved formal goal: reduction of Q F_n coefficients
when Q=p^e<=n<2Q, then monic resultant with X^Q and odd-prime
unit square criterion. For density, formalize the interval
second-moment argument independently with PNT/PV as explicitly
stated dependencies; check availability of these analytic
theorems in Mathlib rather than silently assuming them.
Next commands on a Lean checkout:
  lake exe cache get
  python3 -m unittest discover -s tests
  python3 scripts/verify.py

Next mathematical obligation: prove a variable-prime witness
for every square degree, especially prime squares in the
third dyadic quarter, or derive a global nonsquare obstruction.
Also eliminate the unconditional sparse nonsquare exceptions,
not merely bound their density.

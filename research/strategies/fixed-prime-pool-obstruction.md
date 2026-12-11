# Every finite bank of local primes misses whole Q3 blocks

Refs #1 (scope comment 7585014942), #202, #547 and #566.
This differs from a restricted moving-prime quotient obstruction:
it says that the **actual discriminant is locally square** at
every prime in the chosen fixed bank. No changes to the fixed
target, result, proof graph, route, workflow or verifier.

## Theorem

Let P be any finite set of rational primes. There is a constant
M(P) such that, for every sufficiently large dyadic index k, some
j in [k,k+M(P)] has the following property: for **every odd square**
N in

    (3/2)·2^j ≤ N < (7/4)·2^j,

the rational discriminant of F_N is a square in Q_p for each
p∈P. Thus there is a positive lower density among the strict-Q3
odd squares of degrees that this bank cannot resolve. In
particular no fixed finite prime bank suffices, no matter the
precision allowed at its primes. This says nothing about whether
there is a witness at a prime outside the given bank.

## Band 1 makes the actual local discriminant square

Let p be an odd prime and suppose p^e≤N<2p^e with e≥1.
The normalized polynomial A=p^e F_N lies in Z_(p)[X] and reduces
to X^(p^e), since only j=p^e has v_p(j)=e and the constant is
killed. Let G_N=1+X+⋯+X^(N−1). For N odd,

    Res(G_N,X^(p^e))=(-1)^((N−1)p^e) G_N(0)^(p^e)=1.

This monic resultant computation does not require G_N to be
separable after reduction and so includes p|N. In particular the
actual normalized resultant Res(G_N,A) is a p-unit congruent to
1 modulo p, hence a square in Q_p. At an odd square N, the rational
discriminant equals that resultant times N·p^(−e(N−1)).
The multiplier is a rational square, by the derivative/resultant
formula and N≡1 mod 4. So the *full* discriminant is a local square.

If 2∈P, all the stated Q3 degrees are already local squares at 2:
the mod-8 fingerprint 1 of #566 applies to the normalized harmonic
polynomial also with its constant term, since that added normalized
constant is zero modulo 8 for high dyadic scales. The discriminant
prefactor is square. This use of #566 is the direct modulo-8
normalization, not its density claim.

## Simultaneous Band 1 on whole Q3 blocks

Remove 2 from P and take α=(log_p 2) for the remaining primes,
as a point of the finite-dimensional torus (R/Z)^P. Let U be
the neighborhood of zero given by coordinate distances strictly
less than log_p(8/7), respectively. Whenever jα∈U, choose
integers e_p with

    (7/8)p^e_p < 2^j < (8/7)p^e_p.

At high j every e_p≥1. Multiplying the left inequality by 3/2
and the right by 7/4 shows the entire Q3 interval lies in
[p^e_p,2p^e_p) for every p. It follows that all the odd-square
degrees in that block are locally square at every prime in P.

For completeness the returns of jα to U have bounded gaps.
Pigeonholing the first K^d+1 multiples of α into K^d cubes of
side 1/K yields positive approximate returns to zero, with
errors tending to zero. Either the return indices are unbounded,
or an exact positive period occurs, giving unbounded exact
returns. Therefore −α is a limit of nonnegative multiples, and
G=closure({jα:j≥0}) is a compact subgroup. For every x∈G,
the positive orbit is dense in G and meets the nonempty
relatively open translate U−x. Thus the translates
{U−jα:j≥0} cover G. A finite subcover gives a largest index M;
from every k, one of k,…,k+M is a return. No rational independence
of logarithms of different primes is required. In the empty
odd-prime bank case take M=0.

To infer the stated positive lower density, with degree cutoff X
choose a good j between floor(log_2 X)−2−M and
floor(log_2 X)−2 (for sufficiently large X). Its entire Q3 block
lies below X and contains ≫_P √X odd-square degrees, by counting
odd integer roots in the square-root interval. The total number
of all odd-square degrees below X is O(√X). This argument gives
positive lower relative density, not a claim of a limiting
natural density or a uniform constant over prime banks. The same conclusion
holds even if only squares of odd primes are counted: the prime
number theorem counts ≫_P √X/log X prime roots in the full good
interval below X, and there are O(√X/log X) prime roots total.

### A quantitative escaping-prime lower bound

Apply the same pigeonhole directly to all odd primes p≤B,
with K=ceil(2 log B / log(8/7)). It produces a positive
index j≤K^π(B) satisfying the strict window inequalities.
The exponents e_p are automatically positive: if e_p≤0,
the upper inequality would give 2^j<8/7. Bertrand's
postulate then gives j→∞ with B because one such p
exceeds B/2 (or use the preceding prime). Consequently,
infinitely many whole Q3 blocks are square at all primes
up to B, with log j≪B log log B/log B by the elementary
Chebyshev upper bound for π(B).

Equivalently, along an infinite sequence of whole Q3 blocks,
every witnessing prime, if one exists, exceeds a constant
times

    log log N · log log log N / log log log log N

at every odd square N in those blocks. Indeed put L=log j;
the preceding inequality gives B≫L. If B≥L² the claimed
bound is immediate, and otherwise log B≫log L and
log log B≪log log L, giving B≫L log L/log log L.
Finally N is within constant factors of 2^j throughout
the block. All logarithms in this estimate are natural.
The lower bound concerns witness primes, not the existence
of a witness or of rational-square discriminants.

## Explicit finite controls

At dyadic index 7386 the exponents for p=3,5,7,11,13,17
are 4660,3181,2631,2135,1996,1807. The exact inequalities
7p^e<8·2^7386 and 7·2^7386<8p^e hold simultaneously.
Hence every odd square in that one block is locally square
at every prime ≤17. An earlier example at index 2726 is
checked through prime 11. Candidate search is not part of
either certificate: all verification is exact integer arithmetic.

    python3 Yamamura/Research/check_fixed_prime_pool_obstruction.py
    lake env lean Yamamura/Research/FixedPrimePoolObstruction.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Lean file checks the monomial resultant over any
commutative ring, the exact interval implication, and the
explicit six-odd-prime example. The compact torus and
p-adic assembly are proved above and are not linked Lean
endpoints. A proof still needs a degree-adaptive method
with an unbounded supply of primes, or a different route.

## Lean verification status

`Yamamura.Research.FixedPrimePoolObstruction` compiles under Lean 4.36 and is kernel-checked: the Band-1 monomial resultant over arbitrary commutative rings, the integer window implication, and exact exponent-window controls. Registered as graph node `fixed-prime-pool-obstruction-input`. Simultaneous recurrence of `log_p 2` and the p-adic discriminant-square conclusions remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.FixedPrimePoolObstruction` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,200 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

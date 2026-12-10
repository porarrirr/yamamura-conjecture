# Square-ideal dyadic probes and a fully split cross-conductor rescue

Refs #1 (scope 7575653485 and refinement 7575846492), #465/#467/#469/#471/#508/#511.
Mathematical research and exact refutation testing outside the selected route.
No assertion that the remaining single-conductor fully split angular case
is proved or refuted.

## 1. The exact class-group condition

Let E/Q be a cyclic cubic field split at 2, with the three dyadic
prime ideals P0,P1,P2 cyclically ordered. Write C=Cl(E)/2Cl(E).
Given a binary tuple v=(v0,v1,v2), an element gamma in E^* with
these parities at the three dyadic primes and even valuations at
every other finite prime exists **iff**
```
 v0[P0]+v1[P1]+v2[P2]=0 in C.
```
In one direction write the fractional principal ideal as
P0^v0 P1^v1 P2^v2 J². In the other, a square-root class for
the inverse of the desired product supplies a fractional J,
making precisely that product principal. To obtain an integral
gamma one can clear denominators by a rational square.
Thus odd class order is sufficient but not the exact condition:
membership in 2Cl(E) is enough. No actual strict separation of
those two class conditions at a listed field is assumed.

There is a dichotomy. Since P0P1P2=(2), the three classes sum to
zero. If one vanishes in C, cyclic symmetry makes all vanish.
Otherwise all three are nonzero, and any two sum to the
remaining nonzero class. In that case the only realizable tuples
are 000 and 111; every ratio of a probe and its conjugate has
trivial dyadic parity. Conversely in the zero-class case any
desired tuple is attainable. Lean verifies the additive kernel
statement, not the global ideal-class identification.

Choose a 100 probe and put beta_j=gamma_j/gamma_(j+1).
For the real norm Y from #465, the dyadic signs are still
exactly the nonzero contrasts of the same hidden digit.
A unit of the form 1+4t at a split dyadic place gives the
trivial or unramified quadratic character, so the pairing
with beta depends only on the beta valuation parity there.
At any odd prime the beta valuation is even, and multiplication
by a square replaces beta by a unit. The Hilbert bit thus still
uses only the parity of the Y valuation and the character of
that unit. This remains true at odd primes dividing gamma:
use its local unit squareclass, not an evaluation of the
rational expression with a zero denominator. The search
prefilter avoids those primes when using literal residues.
The real infinite-place signs are trivial for positive Y.
Thus allowing square ideals away from two does not introduce
an additional odd-prime source term in the reciprocity proof.

### Checked probe certificates

Build the integer Gaussian-period convolution table and its
trace discriminant q². First try the known pure-power-of-2
probes and small coefficient differences. Next use a dyadic
ideal lattice: lift the chosen binary evaluation homomorphism
successively to Z/2^k, form an integer kernel lattice for that
evaluation, and find short candidates by LLL. The weighting
uses one trace coordinate plus three scaled differences
(squared Euclidean norm approximates the trace quadratic form).
Nothing about the answer is inferred from LLL; the exact
multiplication determinant and local ranks are separate checks.

If necessary try additional candidates of norm 2^(odd) times
an odd square. For an unramified split odd prime ell, a rank-two
multiplication matrix mod ell says only one ideal factor
vanishes, so its valuation is the even ell-valuation of the
rational norm. At an inert prime check that the norm exponent
is a multiple of six. At q itself, the unique ramified prime
has residue degree one and the even rational exponent suffices.
Rank two mod 2 and an odd 2-exponent give the required 100
dyadic mask, up to cyclic relabeling.

Example q=733: gamma=(-54,-61,-61) in the period basis,
multiplication determinant -966050 = -2*5²*139².
The matrices have rank two at 2,5,139, giving the exact
probe 100 with an even correction at both odd primes.
q=3823: gamma=(55,51,54), determinant -84872 = -2³*103²,
rank two at 2 and 103. The replay through q≤5000, among
74 prime conductors with 2 cubic-split and 3 not cubic-split,
found 47 pure certificates and **19 relaxed certificates**
using the stated bounded searches (8 not certified by those
searches). This is not a class-number computation or
nonexistence result for the other eight.

## 2. An actual above-degree signed condition beyond the old probes

At n=3823²=14,615,329 the degree is in strict Q3. Set
k=floor(log₂ n) and z=2^(k−2). The six retained terms in
2^k F_n modulo 8 have coefficients (4,2,4,1,4,6) at exponents
z,...,6z. Multiplying by the Laurent conjugate gives the
1+4-digit on exponents ±3z, ±4z; the cleared product identity
is verified in Lean. For the real norm at conductor q²,
summing a unit exponent over the lifts mod q² with fixed
residue mod q cancels; at conductor q the two period types
are [3] and [4]=0, as 2 splits. This gives the hidden
nonconstant digit by the same trace computation as #465.
With the relaxed q=3823 probe the actual dyadic contrast is
(1,0,1) in the replay's phase.

A complete sieve checked the 315,748 eligible odd p≤n
that split in E, omitting p=q where the ratio has
residue 1 and valuation zero. When the order f mod q is
even, complex conjugation fixes each prime above p, so
the real relative valuation is even. Otherwise use the
degree of the leading polynomial H_m and the actual
residue degrees f and f or qf at conductors q and q².
Here e=floor(log_p n), m=floor(n/p^e), and the leading
nonmonomial part H_m has degree m−1. A residue degree
at least m rules out its containing that cyclotomic root.
The remaining 1,404 modular gcds at conductor q all
give no primitive station; the upper degree bound
excludes the corresponding 1,404 q² cases. Thus all
lower signed contributions away from two vanish, including
the support at 103 of the square-ideal correction.
Odd p nonsplit in E contribute trivially: beta is a
conjugate ratio, hence a squareclass-trivial unit in their
residue fields after stripping its even valuation.

By Hilbert reciprocity an actual marked odd **ideal**
valuation must occur at some p>n, with no finite cutoff.
This does not show an odd rational valuation at that p:
the two-label cancellation remains possible. As a separate
degree check, the p=11 leading band m=8 gives normalized
unit 2 via a direct modular resultant, a nonsquare.
Thus this degree is nonsquare independently; that
low witness plays no role in forcing the signed upper mark.

## 3. Fully split actual cross-conductor case and faster replay

At another strict-Q3 n=10323²=106,564,329, p=213,128,659
is prime and p=2n+1. The complete split census has just two
stationary roots z=4,928,521 and w=14,432,421, of orders
35,521,443 and 106,564,329 respectively. Both actual
stationary digits are nonzero:
```
 F_n(z)/p = 124,468,428 mod p,
 F_n(w)/p =  43,274,723 mod p.
```
They have different cubic labels 2 and 1 at q=31.
The dyadic contrast and the pair mark are both (1,1,0).
The exact complementary product is 181,661,030; multiplying
by the two digits gives 30,483,828 with Euler sign −1.
Thus this fully split marked **cross-conductor** pair is
rescued by the angular unit despite even rational valuation
2. It is not a counterexample to the narrower same-conductor
angular claim, let alone to Yamamura. #467's original
same-conductor control is again nonsquare.

For the full census adapt the exact carry of #469 but use
only half its table. If A(x)=x^p mod p² and
C(x)=(A(x)−x)/p mod p, then A(p−x)=−A(x) mod p² by binomial
expansion, so C(p−x)=−1−C(x) mod p. A primitive-root sweep
over half the multiplicative group visits each ± class
once, fills the half table, and gives exactly the same
complete angular complement. The new Lean code verifies
the square-zero reflected power formula. Independently,
for p=2n+1 the adjacent-power identity
```
 F_n(t²) = 1 + (2 + A(t−1) − A(t+1))/p mod p
```
evaluates the entire split census with bounded working
memory and one modular power per new t. The two versions
agree on all stationary roots and the complement of the
large cross-conductor case. Independent p² digit lifts use
both direct batched p² inverses and p-inverses corrected
by the Newton square-zero identity at a Teichmüller lift.

## 4. Replays and scope

```
g++ -O3 -std=c++17 -Wall -Wextra -Werror Yamamura/Research/check_fully_split_angular_carry.cpp -o /tmp/ym-angular
python3 Yamamura/Research/check_fully_split_cubic_angular.py
python3 Yamamura/Research/check_fully_split_cubic_angular.py --fields 5000
python3 Yamamura/Research/check_fully_split_cubic_angular.py --relaxed-seed
python3 Yamamura/Research/check_fully_split_cubic_angular.py --cross-reference /tmp/ym-angular
python3 Yamamura/Research/check_fully_split_cubic_angular.py --scan 15500 5000 4 --min-s 9501 --pure-only --fast /tmp/ym-angular
```

The fully split search found the known #467 same-conductor
case and the above new cross-conductor case, no angular
square in these two marked columns. This is not evidence
of an exhaustive universal exclusion. New above-degree
signed support at q=3823 uses the relaxed probe, and the
next mathematical step is to obtain a rational witness
from an otherwise unrescued signed support pattern or
to establish an independent uniform selection mechanism.

### Targeted upper split-pool supplement for q=3823

For the relaxed seed, a separate replay using the
square-block method of #522 examined all 2,376 primes
p≡1 (mod 3823) in (14,615,329, 180,000,000];
it found no stationary root of order q. This is an
explicit bounded search, not an inference from reciprocity.
Within that interval no such prime is 1 mod q², so the
primitive q² roots instead form irreducible binomials
X^q−y with y ranging over the nonidentity q-th roots.
The separate `--relaxed-upper-binomial` replay tests
the actual row-zero polynomial
```
 q + sum_{j=1}^q y^j/j
```
for each prime; additional rows are tested if a label
survives. Together these tests rule out all stationary
roots in the `p≡1 mod q` pool, including the q²
conductors, subject to the stated interval. Thus an
upper Hilbert mark either lies above 180,000,000 or has
nontrivial residue degree at conductor q. In the latter
case it is split in the cubic E but must have odd order
mod q, so that order is at least 7. This does not locate
the guaranteed prime.

To reproduce the order-q part, use the pinned #522 script:
```
git show 3aa897bc669eb8fbcd8e075a06e9b6a10de46667:Yamamura/Research/check_189_square_logderivative.py > /tmp/ym-q-fold.py
python3 /tmp/ym-q-fold.py --n 14615329 --split-scan 3823 14615330 180000000
python3 Yamamura/Research/check_fully_split_cubic_angular.py --relaxed-upper-binomial
```

## Lean verification status

`Yamamura.Research.CubicSquareIdealProbe` compiles under Lean 4.36 and is kernel-checked: the additive probe kernel criterion, dyadic six-term and reflected-power identities, finite norm/unit arithmetic, and exact certificates for the fully split cross pair at `n = 10323²`, `p = 213128659`. Registered as graph node `cubic-square-ideal-probe-input`. Global ideal-class and reciprocity arguments remain unformalized.

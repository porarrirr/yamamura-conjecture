# A mixed Hilbert companion splitting completely at conductor 953

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1);
refs #660, #689, #706–#708, #717–#724. Exploration, no endpoint,
route, graph, toolchain or verifier changes.

For the **actual** harmonic polynomial at n=953², there is an
odd prime p>n with p=1 mod 953 at which at least one of the
two conductor factors has an odd ideal valuation after norming
to the real degree-119 subfield. Both factors have a nontrivial
local squareclass there. This uses the full mixed word and no
rational square hypothesis. The companion need not coincide with
the separately forced octic or septic companions; the statement
does not assert an odd rational valuation.

## Project the mixed word before doing an orientation contrast

Let q be an odd prime with q²|n, where n is an odd square in
strict Q3, and write K=Q(zeta_q),
with cyclic generator sigma and m=q−1. Put alpha=A(zeta_q)
and take beta to be the product of the relative norms
N_(K_(q^j)/K) A(zeta_(q^j)) over the selected higher q-primary
conductors (at least q² in the applications), where A=L F_n.
At each
rational place p put

    w_p(k) = sum over v|p of the Hilbert bit (alpha,sigma^k beta)_v.

Global reciprocity makes the sum of these words zero over F₂,
coordinate by coordinate. At q the word is constant, since
K is totally ramified and tame valuation and angular character
are invariant under the entire decomposition group. For pure
q-power n both factors are units there as well. The archimedean
places of K are complex.

For the dyadic proof let M be the largest power of 2 below n.
Up to a square root-of-unity factor, the normalized A at a
primitive root z has profile

    (L/M) (1+2(z^(M/2)+z^(-M/2))) mod 4.

Indeed the only visible coefficients come from M/2, M and 3M/2.
For each upper relative norm the first jet sums to zero along
the full size-q^(j−1) lift fibre, since q does not divide M/2.
The remaining odd scalar is (L/M)^(q^(j−1)). Thus every conjugate of
beta has the same rational-odd profile modulo 4 up to roots of
unity, which are squares. The dyadic unit Hilbert formula in
an unramified extension multiplies the two first jets and
takes the absolute residue trace. The sum over all dyadic
places of the lower jet is zero: the constant part has even
degree q−1, and the two primitive root sums are both −1.
Consequently the entire dyadic mixed word vanishes.

If p≠2,q has residue order f>1 in K, then w_p is periodic
under the decomposition subgroup. Indeed at any fixed place the
valuation and quadratic unit character are invariant under its
local automorphisms, and hence so is the tame pairing.
Suppose m=2^t h with h odd. Fold the word from length m to h
by adding the entries in each fibre of the cyclic quotient.
A period m/2 is killed by folding in characteristic two.
For each odd prime l|h, multiply the folded word by the
difference operator 1+X^(m/l) in F₂[X]/(X^h−1). This kills
period m/l. Every f>1 contains at least one of these prime-order
subgroups. The differences also kill the constant q-word in
our examples (h>1). Hence **the projected words of all completely
split rational primes sum to zero**, with all nonsplit primes
removed, not just those that are nonsplit in an octic *or*
septic quotient.

For a completely split place before projection write the
mixed word as sum_i of the Hilbert bit of the two branch
squareclasses (alpha_i,beta_(i+k)). Folding k is exactly the
mixed word of the two norms to the real degree-h subfield:
group both i and i+k in their h residue classes and use
bilinearity. If both factors have all their projected branch
valuations even, all tame bits vanish, including after the
differences. Likewise if either has trivial squareclass
on every projected branch. These statements do not assume
that there is a single critical point.

## Exact 953² computation

Here m=952=8·7·17, h=119. The two differences have shifts 136
and 56 before folding. Only 39 below-degree primes split at
q and pass the degree cap of the short leading harmonic row.
The corresponding exact short gcd tests leave only p=1907,
with roots 1461,1094 and divided digits 551,404. At this place
the upper layer is a unit (the order grows by q and the leading
row has degree 476). With generator 3, the lower odd labels
are 0 and 805, and become 0 and 91 after projection to 119.

Use at each lower root y the upper residue norm
Res(X^953−y,H_476). The q-fibre is irreducible over F_1907,
and the residue numerator is a Frobenius power of H_476.
The common clearing-unit character has no effect on the
projected mixed word. All 952 short resultants are computed
and nine compared independently to the direct resultants.
The length-119 projected anchor word has weight 64 and bit mask

    0x7ee7500ee2af8fdd53f742010357e9.

It is coprime to Phi_119 over F₂, so each primitive odd-frequency
factor sees this anchor. The sum of the other completely split
word contributions equals this same nonzero word. This gives
a single split companion above n; each primitive component
needs a contributing prime, but it could be the same prime
for several or all components. No prime scan above n is used.

## The same full projection persists at infinitely many actual degrees

Keep q=953 and p0=1907, and let n0=q². Use simultaneous torus
returns of 2(a−1) log(q) in base 2, base p0, and every base
r where r<=n0 is a prime split at q. These returns can be
taken in any prescribed arithmetic progression a=1 mod theta:
apply Dirichlet's finite-dimensional recurrence to the scaled
vector of logarithms. Choose them near enough that n=q^(2a)
stays in strict Q3 and the leading denominator bands at all
these primes agree with the seed. The seed ratios n0/r are
not integer boundaries, since r does not divide n0. Also
the first p0 lift cutoff floor(p0 n/P) (P the largest p0-power)
is n0 or n0−1. Hence the two divided digits are the seed
values minus 1, or minus 5, as in #724; both remain nonzero.
All selected primes r have v_q(r−1)=1 and leading band b<q,
so no higher layer can contact at those primes. The only
lower contact in the whole preserved finite range is p0.

For the upper angular word at p0, the jth upper conductor
has residue degree q^(j−1) at every lower branch y. Its
relative residue norm is Res(X^(q^(j−1))−y,H_476), up to
Frobenius and one common clearing-unit character. Let D be
the least common multiple of p0^d−1 over the degrees d
of irreducible factors of H_476/X. All d<q, and v_q(p0−1)=1,
so v_q(D)=1 by lifting the exponent. Therefore q^r modulo
D is periodic for **all r>=1**, with period theta the order
of q modulo D/q. The resultants depend on the evaluations
at the nonzero roots of H_476, with multiplicity (the one
zero root contributes −y). Thus the upper character word
starting at j=2 is periodic with period theta, apart from
the constant clearing bit which the projection kills.

Take the torus returns with a=1 mod theta. The extra 2a−2
layers run through an even number of full periods of upper
angular words; they contribute zero over F₂. The same
projected weight-64 word survives. Consequently infinitely
many actual strict-Q3 degrees q^(2a) have a companion split
fully at q **above the fixed cutoff n0=953²**. This is not
a claim that those companions exceed the varying degree,
are unbounded, or are rational odd witnesses. The exact
factorization-degree and divided-digit inputs are replayed;
the simultaneous recurrence and periodicity are written
mathematics.

## What a square-compatible companion would require

If the companion has even full rational valuation, either
the two layers have odd *total* parity, i.e. the prime is
shared odd, or one layer has odd depth in at least two
**distinct real degree-119 branches**. Odd contacts cancelling
within just one projected branch cannot explain this mark.
If p is nonlifted modulo q², the shared-odd option is impossible
and the two distinct real branches must lie in the lower layer.
Indeed for p>n in the nonlifted case X^q−y is the minimal
polynomial of a primitive q² root over its q-th power y in F_p.
A zero of F_n on the fibre forces the q−1 row values
sum_{j=0}^{q−1} y^j/(r+qj), 1<=r<q, to vanish. Their common
rational numerator as a polynomial in r has degree <=q−2,
since sum y^j=0, and is nonzero by evaluation at r=0 after
clearing the denominators. This excludes upper contact.
A shared odd companion therefore splits at q², hence is at
least 4q²+1 (2q²+1 is composite for q=953).

The known split lower anchor at the seed n0 is locally square, so neither
the projected word nor the hypotheses on its two factors
alone imply a rational nonsquare. The first unresolved
step is to use actual harmonic coefficients to exclude the
remaining two-branch lower compensation or cross-layer odd
cancellation at such completely split primes.

## A separate actual pair at 237²: the unresolved companion is lift-split or a full witness

Take n=237²=56169 and q=79. Apply the same mixed projection
to just the conductor 79 and 6241 packets; h=39, the odd
shifts are 26 and 6. At p=1423 the exact conductor-79 root
1054 has depth-one digit 243, and at p=1324158817 the root
216181932 has digit 408145211. Neither lifts its Frobenius
to order one at 6241. Exact upper fibre resultants and all
lower angular coordinates give projected mixed masks

    1423:        0x3933e13145
    1324158817:  0xad7e21da5
    sum:         0x33e4032ce0.

Here the upper field norm for each lower root y is computed
by reducing A into the short binomial fibre X^79−y.
There is no upper contact at these two known primes.
An exact screen of all 42 eligible split primes <=n in the
two packets retains only 1423. The nonzero sum therefore
forces **a third distinct mixed companion**, split at 79 and
above the degree. This is a different criterion from the
self word of the lower layer in #711; the new companion
can a priori involve either packet.

### Removing the nonlifted upper alternative by two actual rows

For p>n whose q-order grows on lifting to q², a root xi
of order q² has minimal polynomial X^q−y over the field
of its qth power y. Thus F_n(xi)=0 forces *every* row of
the remainder to vanish. For conductor q²t, t=1,3,9, set
the root to xi T where T has order t. Including T in the
base field does not absorb the factor q in the relative
degree (ord_t(p) divides 6). The two necessary row values,
for r=0,1, are

    C_r(y,T) = [r=0] + sum_{0<r+qj<=n} y^j T^(r+qj)/(r+qj).

Clear denominators **separately** in each row. They are units
at p>n. To test rational support, write y=w^t and T=w^q with
w of order qt, since q,t are coprime. The two reduced row
polynomials are small compared with A. Their exact norm
bit-length pairs at t=1,3,9 are respectively (80627,396743),
(161254,793485) and (483761,2380454); the gcd is 1 in
every case. This excludes all nonlifted support at p>n
in the three packets 6241, 18723 and 56169 **without** any
lower contact hypothesis. In contrast, the earlier #711
row cut was on the residual support of the conductor-79 norm.
The complementary tame p<=n sector is also empty: the degree
of H_b/X is at least q ord_q(p) for any q-growth contact,
leaving just p=317, b=177. The exact short gcd with X^n−1
is entirely removed by the gcd with X^(n/q)−1. Thus the
three high packets have no q-order growth at any p∤2n.
Neither check excludes the stable-order sector.

Consequently, if the new mixed companion does not split
at 6241, its upper layer is a unit and its odd projected
depth comes from the lower packet. By #711 the unique
lower contact then has odd rational valuation, the
companion is >10^11 (the other split primes through that
bound were excluded), and this nonlifted lower contact is
isolated from every other conductor. In this case it is a
new **full odd-discriminant witness >10^11**. Otherwise a
new fully split prime at 6241 has nontrivial projected
squareclasses in both conductor factors and at least one
odd projected branch. The latter alternative is not
ruled out; in particular this is not an unconditional
claim of a third full rational witness.

Replay `python3 Yamamura/Research/check_full_mixed_sylow_projection.py`
`python3 Yamamura/Research/check_mixed_companion_237.py`, and
`python3 scripts/verify.py`. Lean checks additivity and the
three period cancellations over F₂; local arithmetic and
number-field reciprocity are the written proof and exact replay.

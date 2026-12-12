# Subexponential combined size of fixed-band collisions at prime-square degrees

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651174829), following #683 (bounded-band nonsplit exclusion), #765 (two Hasse signs), #774 (exact collision strata). This is unconditional and concerns actual collision support, not arbitrary formal local profiles. Sparsity is not the missing exclusion of the two signs.

For n=q² with odd prime q, call p an odd tame prime in
leading band b if R=p^a is its largest power at most n
and b=floor(n/R). Say p is a collision if at least two
geometric nonidentity critical roots vanish for the actual
cleared harmonic polynomial modulo p. For the union over
the **fixed bands 1 through 20**, as q tends to infinity,
```
sum over such collision primes p of log p = o(q),
number of such primes = o(q/log q).
```
In particular this is true for every subsequence of
strict-Q3 prime squares, even before applying the
locally-square or two-sign restrictions. The same argument
works for any fixed band b≥4 with 2-transitive harmonic
splitting Galois group. No error term suitable for a
bounded uniform search is asserted, and the higher
unbounded bands, ramified degree primes and p>n are not
covered.

## Rational reduction for a fixed band

For fixed b put
`P_b=1 + X/2 + ... + X^(b−1)/b`. Up to the leading unit,
the normalized polynomial is (X^R P_b(X^R)) modulo p,
because only denominators divisible by R contribute.
Raising to R permutes the critical torsion roots and their
Frobenius orbits. A nonzero contact therefore yields a
root of (P_b) with order q or q². Bands 1 and 2 have
degree respectively 0 and 1, so cannot give a collision.

For sufficiently large q, every such root at any p in a
fixed band is split: here is the fixed-band argument
behind the exterior exclusion of #683. If a Frobenius
orbit has length f>1 then f≤b−1<q. If p≡1 mod q,
the order of p on q²-torsion is either 1 or q, so this
orbit is impossible. Otherwise p−1 is prime to q,
and its orbit norm is 1, since its order divides the
q-primary part of p^f−1 and no q factor is lost on dividing
by p−1. Fix the characteristic-zero splitting field K.
Every product of a nonempty subset of roots of (P_b)
is different from 1: Eneström–Kakeya bounds every modulus
below by b/(b−1)>1. An orbit-norm coincidence is therefore
supported at a prime from a fixed finite set (bad
reductions and primes dividing some subset product minus
1). If p belonged to this set, q would divide one of
the finitely many p^f−1, which fails for all sufficiently
large q. The argument covers every leading exponent a.

Now a split contact is of order q, not q², since p≤q²
and q² cannot divide p−1. Hence p≡1 mod q and p>q.
If a≥2 then p^a>q², contradiction. Thus **every large-q
bounded-band collision is at a prime of depth parameter
a=1**, with
`q²/(b+1) < p ≤ q²/b`, and lies entirely in the conductor
q. At b=3 there is no asymptotic qualifier: a nonsplit
quadratic orbit has norm 3, not 1, so the contradiction
above (or the odd-order inverse argument directly) works
at every tame odd p. The repeated quadratic-root case
cannot produce two geometric contacts.

For b=3 an exact collision test uses u=4α with
u²+6u+48=0. Write
(u^q-4^q=A_q+B_q u) by fast integer multiplication in
the cleared quadratic algebra. Apart from bad small primes,
a Band-3 candidate in the exact interval is a collision iff
it divides both integers. Equivalently the small quadratic
(2X²+3X+6) divides (X^q-1) modulo p and does not contain
the identity. The companion exact scan checked every eligible
interval at prime q≤250000, with no such collision; this
is bounded evidence, not the asymptotic proof. Positive
integer gcd examples (q,p=(113,227),(239,479),(601,6011),
(12641,151693)) all lie outside the Band-3 interval,
so the gcd itself cannot simply be asserted to be 1.

## All root pairs are multiplicatively independent in the listed bands

At b=3 the roots α,β are in Q(sqrt(−39)), with product 3.
Their absolute field norms imply that any multiplicative
relation has opposite exponents. A ratio of distinct roots
is neither 1 nor −1, and this quadratic field has no other
roots of unity. Thus the roots are multiplicatively independent.

At b≥4 suppose the splitting group of (P_b) is 2-transitive.
Absolute norms of each root are the same power of b>1.
A multiplicative relation again gives a root-of-unity ratio.
Two-transitivity propagates that property to every pair;
all roots would then have the same complex modulus R_0.
Since the real polynomial's roots are stable under complex
conjugation, the polynomial must be proportional to
(X^{b-1}P_b(R_0^2/X)). Comparing its top two coefficients
gives (R_0^2=2b/(b-1)), while the product of root moduli
is (R_0^{b-1}=b). This would imply
(2^{b-1}b^{b-3}=(b-1)^{b-1}), impossible by a prime
divisor of b.

For b=4,...,20 the companion table independently certifies
an irreducible good reduction and a squarefree good reduction
of cycle type (1,b−2), using modular Frobenius tests. Gauss's
lemma gives irreducibility over Q and Dedekind's Frobenius
criterion gives the indicated cycle. A transitive group with
such a cycle is 2-transitive: the stabilizer of its fixed
point already acts transitively on all the others.

## Deduce the combined logarithmic upper bound

Apply Corollary 1, inequality (1.3) of
[Corvaja–Zannier, *A lower bound for the height of a rational function at S-unit points*](https://arxiv.org/abs/math/0311030)
to ((alpha^q,eta^q)), for each fixed root pair in K.
These pairs are multiplicatively independent and belong to
a fixed finitely generated S-unit group. Heights grow at
most linearly in q. Consequently the sum of common
nonarchimedean positive valuation contributions of
(alpha^q-1,eta^q-1) is o(q). For a split stationary
pair at p, choose a prime of K above p; since critical
roots reduce distinctly at the good primes, some pair
reduces to q-th roots of unity there. At this place the
common contribution is at least ((log p)/[K:mathbf Q]).
Sum over the finitely many root pairs and fixed bands.
Finally p is bounded below by a fixed multiple of q², so
the count is o(q/log q). This controls the size of actual
collision support; it does not show no collisions, an odd
character disagreement, or a pointwise nonsquare.

## Replay

- Run `python3 Yamamura/Research/check_bounded_band_pair_certificates.py`
  with python-flint (17 exact modular pairs and 15 quadratic
  controls).
- Compile `check_band_three_double_scan.cpp` as C++17
  and run with `250000 0` (all prime-square degrees in the
  range, no strict-Q3 filter). Only candidates passing the
  order-of-3 test require the independent deterministic
  trial division by the exact small-prime sieve list.
- `python3 scripts/verify.py`. Lean covers the split-order
  classification, restriction to leading exponent one and
  the cleared quadratic multiplication formula. The number
  field, group and subspace theorem bridges above are written.

## Fixed mixed cofactor and fixed exponent

The same proof gives logarithmic product o(q^(E−1)) and
count o(q^(E−1)/log q) at n=Aq^E, for any *fixed* odd A
and fixed even E≥2, as the odd prime q tends to infinity.
In particular it applies with the original o(q) strength
to every fixed odd square cofactor A times q².
The condition on the verified fixed bands is unchanged.

To see this, take q∤A and q>b, and write the order of a
contact as s q^j with s|A, 0≤j≤E. If j=0 the contact gives
a fixed nonzero cyclotomic resultant obstruction, since
the harmonic roots have modulus greater than one. If
j>0 but p≢1 mod q, then the product on its Frobenius orbit
has order dividing A: the q-primary contribution to the
norm is killed by the geometric sum, since p−1 is prime
to q. Such an orbit again forces p into a fixed finite
set, by applying the A-th power to a characteristic-zero
subset product. There is no new orbit assumption on its
A-primary part.

In the remaining cases, the Frobenius order on the
q-primary part is a power of q because p≡1 mod q. It
divides f≤b−1, so it is one; in particular q^j divides
p−1. If any contact has j=E then p=k q^E+1, with
1≤k<A by p≤n. This contributes at most A−1 primes and
O_A,E(log q) logarithmic weight. Excluding these and the
fixed exceptional primes, any pair of stationary roots
has both orders dividing A q^(E−1). Apply exactly the
same Corvaja–Zannier bound to the exponent A q^(E−1).
Each remaining p exceeds q, which gives the count bound.
The original pure q² proof has the additional sharper
leading-exponent-one statement; that is not claimed for
mixed degrees.

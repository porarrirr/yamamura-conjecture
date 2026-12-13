# A last-digit escape for square overlap, independent of the paired-prime sizes

Refs #870, #890. The reciprocal regular product parallels #46 and #628.
The new use here is to test the *individual* q² layer when a residue-degree
jump prevents contact; the whole-product character can be +1. The jump
exclusion is also an elementary special case of #253. The finite-probe
and small-support refinements use the periodicity and exclusion ideas
of #332 and #862. No GRH is needed.

## Pointwise criterion

Let q,p be odd primes, n=q², L=lcm(1,...,n), A=L F_n with constant
term L, and N_j=Res(Φ_{q^j},A), j=1,2. Write N₁=u²r, N₂=v²s with
positive integers and D=gcd(r,s) as in #890. Suppose

    (p−1)p^a ≤ n < p^(a+1),      (q/p)=−1.

Here a≥0 is an integer. In fact a≥1: otherwise p=n+1 would be even.
The Legendre hypothesis already excludes p=q, and p(p−1)≤q² now gives
p<q. Then either of the following conditions makes **N₂ nonsquare**:

1. p^(q−1) is not 1 modulo q²;
2. ord_q(p)>p−2.

Condition 2 makes **both** N₁ and N₂ nonsquares. For instance it
holds if q≡1 mod 2^d for some 2^d>p: quadratic reciprocity gives
(p/q)=−1, so ord_q(p) contains the entire 2-part of q−1.

In particular a **square D**, including D=1, now implies a nonsquare
N₁N₂. Indeed a square product would make (r/D)(s/D) square, and
these two factors are coprime, forcing both N_j square. Equivalently
some rational prime has odd total valuation. We do not claim D is
square on any specified family. The detected nonzero character at p
is a unit test, not a claim that p is the odd-valuation prime.

### Proof

In characteristic p put

    H(X) = sum_{i=1}^{p−1} X^i/i,    P(X)=H(X)/X.

The maximal denominators give A(X)=(L/p^a) H(X^(p^a)) modulo p.
For m=q^j, p-powering permutes the primitive m-th roots. The scalar
is a nonzero unit raised to the even exponent φ(m). The change
i↦p−i gives H(x^(-1))=−x^(-p)H(x). Thus

    T(x) = H(x)/(1−x)^p

is invariant under inversion away from 0,1. The product of T over
one representative from each inverse pair is fixed by Frobenius
and lies in F_p. Consequently, with no assumption on splitting,

    N_j = (L/p^a)^φ(m) Φ_m(1)^p (product over pairs T(x))²   mod p.

Here Φ_m(1)=q. Thus N_j has symbol −1 when there is no contact,
i.e. no primitive m-th root is a zero of P. Such a contact requires
ord_m(p)≤deg P=p−2 by the minimal polynomial degree over F_p.
Condition 2 therefore excludes contact at both levels. Under condition
1 the order modulo q² is divisible by q: it divides q(q−1) but not
q−1. Since q>p−2, upper contact is impossible as claimed.

More precisely, if both D and N₁N₂ are square then **every** full
digit p with (q/p)=−1 must have p^(q−1)=1 mod q² and genuine contacts
on **both** levels. An exact remaining parameter is the following
singular correction bit for each j. In the unramified p-adic extension
containing the roots, take the actual primitive m-th roots z whose
reductions are contacts; set

    U_j = product over these z of A(z) / ((L/p^a)(1−z)^(p^(a+1))).

The contact set is Frobenius stable, so the product belongs to Q_p.
At the remaining roots this same ratio reduces to T(z^(p^a)) and has
a nonzero square product by the same inverse-pair argument. The total
denominator product is (L/p^a)^φ(m) q^(p^(a+1)). Hence N_j can be
square only if v_p(U_j) is even and its p-free unit has Legendre
symbol −1. This separates the contact-free rejection from the harder
singular arithmetic, without a cutoff on the global paired primes.

## A positive lower density family for each fixed probe

Fix any odd prime p and 0<α<1/3. For all sufficiently large X there
are ≫_{p,α} X/log X primes q≤X with strict-Q3 n=q², a full leading
base-p digit, and both individual characters −1 at p, for which
no prime ≤q^α divides N₁N₂. In particular each N_j has an actual
odd rational valuation **above q^α**, and when D is square such a
valuation survives in N₁N₂.

Choose 2^d>p and a fixed reduced class q≡1 mod 2^d, q≡b mod p with
b a nonsquare. In logarithms base 2, the full-digit intervals for n
have left endpoints log₂(p−1)+a log₂ p and length log₂(p/(p−1))>0.
The strict-Q3 windows are translates by integers of
(log₂(3/2),log₂(7/4)). Since log₂ p is irrational, a nonempty open
set of phases gives intersection of length ≥δ_p>0, and returns
to this open set have bounded gaps: finitely many translates by
nonnegative rotation iterates cover the circle by compactness.
Consequently for every sufficiently large X some such subinterval
has square roots contained in [c_p X,X] with length ≥c'_p X.
The fixed-progression prime number theorem gives ≫_p X/log X primes
in the class there, all satisfying condition 2.

For a prime ℓ≤X^α, ℓ≠q, reduction as above with the actual leading
digit b_ℓ gives a scalar times the ℓ-power substitution of
sum_{i=1}^{b_ℓ} X^i/i. Contact therefore requires q | ℓ^f−1 for
some 1≤f<ℓ. The log of the product of all t^f−1 for integers
2≤t≤X^α and 1≤f<t is O(X^(3α) log X). It thus excludes at most
O(X^(3α)) primes q≥c_p X. This proves the claim. Nothing in this
argument transfers a result from one q to a nearby prescribed q.

**Escape from any previously fixed finite list.** Given a finite set
of odd primes B, p may be chosen arbitrarily large and prime to

    M = lcm(ℓ, ℓ^f−1 : ℓ in B, 1≤f≤ℓ−2).

Impose q≡1 mod M as well as the preceding conditions. All constants
in the density bound can now depend on B,p. At ℓ in B, each root x
of the leading digit polynomial after removal of the factor X has
multiplicative order dividing ℓ^f−1 for some f≤ℓ−2. Hence x^q=x.
At x≠1 both Φ_q(x) and Φ_{q²}(x) are 1 by geometric summation;
at x=1 they are q=1 mod ℓ. The leading coefficient to an even
power, the scalar and the monomial contribute only unit squares.
Both actual norms therefore have square units at every ℓ in B,
even as the new p forces both characters negative. This is not
an assertion that *all* smaller or all second-band tests fail.

## Exact anchor, not an overlap computation

At q=58,490,881 and p=1,279 we have a=4, n=3,421,183,160,156,161
and M₂=2,251,799,813,685,248 the largest dyadic power below n.
The inequalities 6M₂<4n<7M₂ and the full digit hold, q≡1 mod 2048,
(q/p)=−1 and p^(q−1) mod q² = 649,714,717,458,047. Both individual
norms are thus nonsquare, while the product is a square unit at p.
Direct geometric-sum resultants modulo P yield scalar-stripped
values 168 and 11. Neither a square D nor residuality is assumed
or asserted for the anchor.

A second anchor genuinely needs the Fermat-quotient alternative.
At $q=119,174,329$, $p=242,171$, $a=2$, the full digit and strict Q3
hold and $(q/p)=-1$. The exact lower order is $34,216<p-2$, so the
order cutoff alone gives no conclusion. But
$p^{q-1}\not\equiv1\pmod{q^2}$ (remainder $3,007,213,436,788,816$),
so the upper norm is nonsquare even here. No square overlap is asserted.

    python3 Yamamura/Research/check_full_digit_escape.py
    python3 Yamamura/Research/check_full_digit_escape.py --flint

The first replay uses the standard library, the second also uses
python-flint 0.9.0. Lean 4.36.0 verifies the finite-log inversion and centered invariance
in `FullBandFiniteLog.lean`. The cyclotomic and density arguments
are paper proofs. A separate resultant-ratio implementation also
reproduced the two displayed residues. The unresolved global step remains forcing a selector at
each prescribed root, or ruling out its simultaneous failure.

## Limitation of this selector

The [density obstruction](../failures/full-digit-selector-obstruction.md)
shows that a positive share of the strict-Q3 prime roots have no
full-digit probe at any odd prime. Over 7/16 of reciprocal-prime
mass has no negative full-digit probe before any order or contact
test. This does not preclude a result on actual residual roots,
and the exact no-probe controls have other second-band witnesses.

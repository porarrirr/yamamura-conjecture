# Factor-free oriented content and actual quadratic projection at prime squares

Refs #1, #539, #623, #655, #659–#662. Target/exploration;
the fixed statement and verification infrastructure are untouched.

## An exact cross-content cut without factoring either norm

Work in an integral quadratic basis 1,w, w²=−w−k. In the
imaginary prime-conductor application w is the sum of the
quadratic-residue q-th powers of ζ_q, k=(q+1)/4. For
α=a+bw and β=c+dw, write αβ=A+Bw. Then

    A = ac−kbd,       B = ad+bc−bd,
    N(α) = a²−ab+kb²,
    A(a−b)+kbB = N(α)c,      aB−bA = N(α)d.

For every positive integer m, if α is primitive (gcd(a,b)=1)
and m divides both N(α) and B, these identities imply that m
divides A: they give m|A(a−b) and m|Ab, hence m|Aa, and
a Bézout relation gives the claim. This direction does not
require β primitive.

Conversely if β is primitive and m divides A,B, the same
identities give m dividing both N(α)c,N(α)d, so m|N(α).
Writing ct for positive coefficient gcd gives the exact formulas

    gcd(N(α), ct(αβ)) = gcd(N(α), B)       (α primitive),
    ct(αβ) = gcd(N(α), B)                 (α,β primitive).

For nonprimitive actual factors, first remove their rational
contents to use the second identity. The first identity applies
to a raw upper factor and recovers the product's content
valuation at every prime dividing the lower norm, cut off
at that lower valuation. It therefore needs only the upper
coordinates modulo the lower norm, not the full upper integers.

At unramified split p dividing the lower primitive norm, α has
a positive depth at just one place. The residue of B diagnoses
whether β meets the *opposite* place. The upper norm modulo the
lower norm independently tests whether β meets either place.
These two residues distinguish a private lower prime,
same-label-only common support, and support at the opposite
label (possibly also at the same place in a raw upper packet).
This is not recoverable from the two rational norms alone:
with k=2, α=3+2w has norm 11, and the pair (α,α) has content
1 while (α,conjugate α) has content 11, with the same two norms
in both cases. This orientation control is Lean-checked.

A separate factor-free rational certificate starts from U=N(α)
and V=N(β), now allowing the actual factors. Repeatedly divide
U by its gcd with V until the gcd is 1. The surviving U₀ has
exactly the valuations of U at primes absent from V. If U₀
is nonsquare then some prime has odd rational valuation in the
full discriminant product. This needs no prime factorization;
it does not assert that U₀ is nonsquare for every q.

## Actual upper projection through a prime-order kernel

For n=q² and A=L_n F_n, let x=ζ_(q²), y=x^q=ζ_q, and write

    K_q = Q(y), K_(q²) = K_q[x],   x^q=y.

The q-element kernel of reduction to conductor q is generated
by x↦x^(1+q); its norm commutes with the half-group norm from
K_q to the quadratic subfield. Work integrally in
Z[y]/Φ_q(y)[x]/(x^q−y), which is free on x^0,...,x^(q−1)
because the defining polynomial is monic. Split the q-element
orbit into products B,C of (q−1)/2 and (q+1)/2 consecutive
conjugates. In B=Σx^i B_i(y), C=Σx^i C_i(y), the invariant
coordinate of BC is exactly

    B₀ C₀ + y Σ_{i=1}^{q−1} B_i C_(q−i)  (mod Φ_q(y)).

This follows by enumerating the pairs of exponents that add
to 0 or q. Because BC is the complete kernel norm, it is
invariant and every other coordinate vanishes; one never
needs their large integer coefficients. The reciprocal
norm and power-basis identities above are established
without change to the actual polynomial or conductor.

A coefficient-height accounting explains the gain independently
of the benchmark. For H-bit input coefficients, after m
conjugates the reduced coefficients have O(m(H+log q)) bits:
one convolution and the cyclotomic fold cost only an O(log q)
height increment per factor, and automorphisms are permutations
followed by a fold. The direct q²-field product can hold
O(q²) coefficients after O(q²) conjugates. Staging holds
O(q²) coefficients after at most q conjugates, then O(q)
coefficients after O(q²) conjugates. Thus the coefficient
payload bound falls from O(q⁴(H+log q)) to O(q³(H+log q)).
This is not a bound on the peak allocation of a particular
multiplication routine. Even the elementary bound L_n≤n!
gives H=O(q² log q) for the actual inputs.


The replay constructs both actual quadratic pairs via this
tower calculation, checks the final coefficient pattern against
the Gaussian period, and independently redoes orbit products
modulo three primes via ordinary polynomial remainder, with
no staged extraction. For q=7,11 the one-shot integer upper
norm equals the staged result as well. A baseline without
the final invariant-coordinate optimization was killed with
exit 137 for q=79 in the available ~10 GiB environment;
the projected convolution reduces this peak without changing
the result. The successful q=79 run measured 7,930,912 KiB RSS
and should be replayed alone on a machine with adequate headroom.
Repeating concurrently with other work, even with experimental
coefficient tiling, also hit exit 137 in this environment. There
is no claim that this alone scales to q=167.

## Exact localized success, not a finite-degree extension

The exact contents of the lower and upper factors, their
primitive cross-content, and the full projected product are
all 1 at q=7,11,23,47,79. For the Q3 anchor q=79 the two
full projected coordinates have 28,072,321 and 28,072,319
bits. Thus g=1 directly contradicts the required (79/g)=−1
of #661 if the discriminant were square. It also fails the
square hypothesis at q=7. The other three are non-Q3 controls.
The saturated private rational lower parts are nonsquares
in all five computations; at 79² the private part has
701,806 bits. This directly discharges the actual content
obligation at the anchor (which was already covered by
other methods), not a universal primitivity statement. In particular
at these two Q3 degrees there is no inert prime of the full norm
and no prime with both projected places active, even above the
degree: either would make the computed g divisible by that prime.
The ramified prime q and the prime 2 are units.

At q=7,11,23 the replay also recomputes the upper projection
*only modulo the exact lower norm*, in a possibly composite
ring. Monic additive folds require no coefficient inverses.
It reproduces both the truncated content gcd and the private
norm part without needing the exact upper projection as an
input to this independent modular computation.

## Explicit actual private lifts below and above the degree

The full leading-digit gcd at p=317 gives exactly the root
x=218, of order 79. Since p≡1 mod79 but not mod79², the
upper packet is a unit by the order-jump cut. At the
Teichmüller lift w=4973 mod p² with w^79=1, the
p-divisible part of pF_n(w) is 3170 mod p²; the
remaining part after division by p is 286 mod p, including
the constant. Hence pF_n(w)≡93832=317·296 mod p²,
giving exactly one odd normalized contribution and an
actual full-discriminant nonsquare. This degree was already
covered; the point is a direct noncancelling private certificate
and a check independent of large integer norm arithmetic.

Two independent **above-degree** checks exercise exactly the
fully split sector still allowed by the preceding PRs. At 79²,
p=137303=22n+1, the unique singular nonidentity root is
66228, of exact order n. Its Teichmüller lift is
10368227667 mod p² and the divided depth-one digit is 122963.
At 167², p=278891=10n+1, the corresponding values are
157808, 43915450232, and 45711. Each uniqueness assertion
uses the complete actual gcd with X^n−1, removing X=1.
Each first nonzero digit is checked twice, once using direct
mod-p² inverses and once by lifting mod-p inverses.
There is no other singular point of either conductor at
that prime, so the valuation is odd in the **full** product
even though the prime is fully split. These are explicit
upper-conductor certificates at already covered degrees
and do not imply a private split witness for any prescribed q.


## Failure of a derivative-only primitivity proof

See [the explicit shifted countermodel](../failures/imaginary-content-derivative-only.md).
At the **same** Q3 degree 79², the marked split prime
37447=6n+1 becomes active in both opposite quadratic
labels of the upper conductor when the constant is changed
to 568057. The two depths are exactly one, and the full
local resultant is square. The derivative and both leading
2- and 3-adic data are unchanged. This does not refute any
claim about the actual constant-one polynomial, for which
the exact content is 1. It rules out claiming that the
stationary derivative or the low local signatures alone
exclude all the required opposite-label activity.

## Replay and outstanding proof obligation

    python3 Yamamura/Research/check_actual_imaginary_content.py 7 11 23 47 79
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the norm product, exact cross-content formula
(with and without upper primitivity), opposite-label norm
countermodel, carry identity and exact digit arithmetic. The orbit and
discriminant connections are written proofs and independent
computations, not a verified final endpoint. Remaining:
find a uniform reason the **actual** marked projected
content cannot satisfy #661/#662, or a uniform private
odd-valuation/full-nonsquare-unit witness. A finite batch
of exact coefficient contents alone does not close this gap.

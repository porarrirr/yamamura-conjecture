# Complete marked Hasse products from one unfactored saturation root

Scope #1 comment 7650031255; combines #693, #754–#755,
#757, #760 and the new #765. The algorithm gives a
sufficient, checkable certificate, not a promise that the
composite Euclidean chart always succeeds.

## Balance certificate and factor-free aggregation

Let n be an odd square, A=L_n F_n, G=(X^n−1)/(X−1),
and W,J the constant and first coefficients of Res(G,A+T).
Let C=gcd(W,J), remove its full degree-prime primary part to
obtain C_t, and saturate W at C_t: write W=Cpart · Out with
Cpart supported exactly on the tame collision primes and Out
coprime to Cpart. This uses repeated gcd and division, not
factorization. The completeness of C_t is the scalar collision
criterion of #697/#755.

If Cpart is not a square, at least one tame collision has
odd full valuation, so all local squares are impossible. Else
write Cpart=M². We do **not** assume M squarefree. Work over
Z/M using the full integral A, and attempt a monic Euclidean
chart for gcd(G,A). Whenever the leading coefficient of an
intermediate remainder is nonunit, take its gcd with the
modulus and saturate by all associated prime powers. If this
gives a proper coprime partition, recurse on its two factors;
if it is the full support and a nonunit persists, report
that the certificate is inconclusive. No prime factoring
is needed. On a successful chart with a monic degree-two
gcd, both G and A are divisible by it over the chart,
and all the unit-pivot Bézout reductions specialize to the
exact degree-two gcd in every residue field on the chart.

For p|M write t=v_p(M). Since p∤n, the common factor of
degree two lifts to two geometric positions in the unramified
critical algebra, and its complement is a unit there.
The chart divisibility proves A vanishes to depth at least t
at each position; from v_p(W)=2t both depths are **exactly t**.
Thus the equality of depths is certified, not postulated.
If t is even, both Hasse signs at p are +, since all
trace weights can then be made units by square scaling.
If t is odd, apply #765 with no even-depth correction. Put
g the chart gcd, w=G/g, j=A/g, and rho=Res(w,j) modulo the
chart. Their local characters are well-defined units. The
normalized angular character is chi_p(Out), because
W/p^(2t)=(M/p^t)^2 Out.

Consequently the **actual product of both Hasse signs** over
the entire certified tame collision set is

    Jacobi(Out | M) ·
    ( ∏_charts Jacobi(g(1) rho | m_chart),
      ∏_charts Jacobi(rho | m_chart) ).

The repeated factors of M give precisely the needed parity:
odd t counts the sign once and even t contributes trivially.
This holds for a nonsplit degree-two orbit as well as split
pairs. If the product of angular characters is negative then
some collision is already locally nonsquare. If it is positive
one cannot infer each local square; the formula nevertheless
tests the exact two actual sign products. One can also apply
this to a known subset of marked primes, in which case only that
subset is certified. At degree primes the separate #754
formula must be used.

The same proof works for any externally specified uniform
even contact degree h, if Cpart is a perfect h-th power and the
successful lifted charts all have degree h. Equal local depths
then follow from saturation and lifted divisibility, and the
same parity-weighted Jacobi rule applies. This note implements
degree 2. Failure of pivots or nonuniform contact degree is
not a contradiction to local squareness.

## A complete actual control: outside strict Q3, the conjunction can hold

At n=2025=45² (fourth dyadic quarter, **not** strict Q3),
the exact scalar jet using the immutable #755 implementation
has complete collision support **{3,17,19,151}**. The tame
saturation root is 48773=17·19·151; the three chart moduli give
individual Hasse pairs respectively (+,−),(+,+),(−,−).
Each cleared valuation is 2 and its normalized unit
respectively 9,11,100 is square. Thus the **complete tame**
sign product is (−,+).

At 3 the cleared valuation is 80 and normalized unit 1.
The normalized leading digit has degree 2 and its only
nonzero root is the identity mod 3. Its identity depth is
one (eight reindexed terms give residue 6 mod 9), below the
#700/#704 threshold. The identity fibre is square and removable;
all nonidentity tame fibres have depth zero and the shallow
transfer leaves unit forms. Their signs are therefore both +.
There is no collision at 5. Hence **every actual collision
prime at this degree is locally square and the product at
the entire collision set is (−,+)**. Nonetheless a separate
Band-2 prime 29 has normalized nonresidue 26, so the actual
polynomial's discriminant is not rationally square. This
outside-Q3 observation is not an example or proof for the
strict-Q3 task.

## Verification and replay boundary

A standalone (n=25) full integer characteristic pencil
certifies its complete actual collision set {31}, angular
product − and signs (+,−). A CRT chart at the actual three
marked sites of #760 gives (−,+) (not a complete support test).
Two synthetic controls include an intact composite chart
and an intact repeated-prime-power chart with exact balanced
depths 2 and 1; the even-depth site is omitted by Jacobi
parity exactly as predicted.

    python3 Yamamura/Research/check_global_tame_pair_jacobi.py
    curl -fsS https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/a6e345783b77148948a3607dedce737f5d2e5d28/Yamamura/Research/check_relative_collision_derivative.py -o /tmp/jet755.py
    python3 Yamamura/Research/check_global_tame_pair_jacobi.py /tmp/jet755.py
    python3 scripts/verify.py

The pinned jet is checked by SHA-256 before the n=2025
replay. Lean proves removal of square factors in the
Jacobi symbol and multiplication across charts; the
factor-free algorithm and local-field/Hasse link are
written proofs. Finding an incompatibility at the
complete collision set of every strict-Q3 square
remains open.

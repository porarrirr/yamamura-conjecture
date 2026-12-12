# A factorization-free certificate for angular weight outside collisions

Follow-up to [the real-coordinate reciprocity transfer](real-angular-reciprocity.md).
The remaining problem is to force a private odd valuation,
not merely a negative primitive angular product. The
case \(n=1315485^2,p=811\) shows why the collision
part must be evaluated separately.

## 1. Restrict the actual marker to the exact collision support

For one conductor \(d\), let \(W_d\) be its actual
cleared critical norm and \(J_d\) the first
coefficient of \(\operatorname{Res}(\Phi_d,A+T)\).
The positive integer
\[
 B=n\,\gcd(W_d,J_d)\prod_{d'\ne d,\ d'\mid n,\ d'>1}
                     \gcd(W_d,W_{d'})
\]
marks all degree primes and all possible collisions
involving the selected conductor. For \(p\nmid n\),
the first-jet factor vanishes at a supporting prime
exactly when two or more geometric contacts occur
inside that conductor. This follows by differentiating
the product of its linear factors over an algebraic
closure of the residue field. The other gcds detect
contacts in any different conductor. Only support
is used, so no depth claim is hidden in \(B\).

Retain the notation of the real transfer:
\(A=U+zV\), \(S=U+V\), \(D=N_{K/F}(A)\),
\(\mathfrak b=(U,V)\). In \(F\) set
\(I=(D)/\mathfrak b^2\), an integral ideal, and
remove from it the primes over 2 and (at a prime
power conductor) the prime over its degree prime.
These are precisely the exclusions in the angular
product. Call the result again \(I\). On this support
every residual contact splits in \(K/F\), with a
single primitive prime above it; its angle is the
character of \(SV\) after division by the square
of the local generator of \(\mathfrak b\).

To restrict \(I\) to the primes of \(B\) without
factoring, start with \(I+BO_F\) and repeatedly
replace the current ideal \(J\) by \(I+J^2\) until
stable. Valuations double up to those in \(I\),
so the limit is exactly the saturated collision ideal.
Choose \(g\in\mathfrak b\) such that
\((g)+\mathfrak b J=\mathfrak b\), verified by lattice
equality. Such a \(g\) exists because an invertible
ideal modulo a finite local product is free of rank
one; it can be found by a finite search over
\(\mathfrak b/\mathfrak b J\) and checked by HNF.
Then the unique class
\[
 SV-hg^2\in\mathfrak b^2J,\qquad h\in O_F/J
\]
is the normalized angle on that quotient. Solving
this integral lattice congruence uses no prime
factorization. The candidate \(h\) is a unit:
on every support prime the primitive values of
\(S,V\) are both units by the real pivot proof.

## 2. Read the quadratic ideal character by Smith factors

Let \(R=O_F/J\) have odd cardinality. The sign of the
permutation multiplication by \(h\) on its additive
group is the exact quadratic character
\[
 \operatorname{sgn}(x\mapsto hx)
    =\prod_{P\mid J}\chi_{k_P}(h)^{v_P(J)}.
\]
Indeed decompose into the local ideal quotients and
then their residue layers, each of which is a copy
of \(k_P\). Every fibre has odd size, so signs
multiply across each extension. On a finite field
the additive permutation's sign is the Legendre
character of its linear determinant over its
prime field, hence precisely \(\chi_{k_P}(h)\).
The same last assertion follows by elementary
matrix generation: transvections are even and
one-dimensional scalings obey Zolotarev's lemma.

This sign has a direct prime-factorization-free
implementation. Let the integer Smith invariants of
the lattice be positive odd \(s_1\mid\cdots\mid s_r\),
and let \(A_{ik}\) be the matrix of multiplication
in its Smith basis. Put \(s_0=1\) and
\(d_j=s_j/s_{j-1}\). Then the torsion filtration
\(R[s_j]\) has successive quotients
\((\mathbf Z/d_j)^{r-j+1}\) (in increasing \(j\)).
In that quotient the suffix multiplication matrix
is
\[
 M^{(j)}_{ik}= A_{ik}\,s_k/s_i\pmod{d_j},\qquad i,k\ge j.
\]
The entries are integral by the homomorphism
condition \(s_i\mid A_{ik}s_k\). Therefore the
required sign is
\[
 \prod_{j:d_j>1}\left(\frac{\det M^{(j)}}{d_j}\right).
\]
Jacobi symbols are evaluated by Euclidean reciprocity,
with no prime factorization. The proof of the
permutation formula on \((\mathbf Z/m)^r\) uses
CRT and the prime-power residue layers; the
implementation only needs determinant and Jacobi.

## 3. What would now prove odd full valuation

Let \(\Theta_{\mathrm{bad}}\) be this quotient
sign, and \(\Theta_d\) the total real-index
formula in the previous note. If
\(\Theta_d\Theta_{\mathrm{bad}}=-1\), some residual
negative angular factor of odd depth lies outside
the complete support of \(B\). Its prime is
tame, has one geometric contact in the whole
critical product, hence residue degree one, and
its odd valuation survives in the full rational
discriminant. No primitive prime needs to be
located to make this inference.

Neither the sign nor its negativity is presumed
uniform. In particular the two actual contact
blocks at \(p=811\) have bad character -1, so
discarding their contribution by assumption would
give an invalid proof. At 441 the full cross and
jet gcds already provide the stronger direct
certificate. This method describes what to do
when the ambiguity modulus is genuinely nonunit;
it does not prove that the prescribed degree
always leaves a negative outside character.

## 4. A nonunit actual collision mask can absorb the whole sign

At the actual constant-one \(n=25,d=5\), the exact
scalar-jet gcd is 31 and the cross gcd with the
conductor-25 packet is 1. The real common ideal is
the unit ideal. The real norm is divisible by 31
in both real coordinates and the stripped norm is
a unit at both places, so the full collision ideal
is exactly \(31 O_F\). The unit to evaluate is
\(SV\equiv7+25t\pmod{31}\).
Its Smith sign is -1, and the total angular product
is also -1 by the prime-power formula. The outside
product is therefore **+1, with all aggregate
negativity absorbed at the actual collision**.
The full discriminant is nevertheless nonsquare:
the independent private prime 11 has odd valuation
and **positive** angular marker. Even the exact
negative-outside certificate is sufficient only,
and a general proof needs more than this one
angular statistic. See
[the failed auxiliary claim](../failures/angular-sign-exhausted-at-25.md).

## 5. An adaptive cyclotomic-unit exponent rescues the actual 25 test

For any \(a\) prime to \(d\), replace the marker by
\(1-z^a\), keeping the same collision ideal.
In the real quotient the primitive root is exactly
\(-U'/V'\) at every support place to its full residual
depth, where primes denote division by the chosen
local generator of \(\mathfrak b\). Both coordinates
are units there. Thus the new multiplier is
\(1-(-U'/V')^a\) in the quotient. The same Smith
engine computes its bad sign; no upper roots or
new collision modulus need be computed.

The total scalar factor for this exponent is known
too. Change the real-coordinate basis to \(1,z^a\).
This preserves the common ideal because it is an
integral invertible basis change, and the real
angular unit \(2-z^a-z^{-a}\) differs from
\(2-z-z^{-1}\) by the square of the real sine ratio.
The dyadic proof is unchanged: the denominator
\(z^a-z^{-a}\) is a unit there, the norm is unchanged,
and the trace ratio still reduces to 1. For mixed
conductors the total sign is therefore the same
for every invertible \(a\). At a prime-power
conductor, the only possible change is the ramified
odd-pivot residue: \((z^a-z^{-a})/(z-z^{-1})\)
reduces to \(a\) at the degree prime. Thus the total
sign changes by \((a/q)^\epsilon\), where
\(\epsilon\in\{0,1\}\) is the possible ramified
residual exponent. Even pivots are unchanged and
normalizing by the new real uniformizer only
introduces a square residue, since its ratio
reduces to \(a^2\).

At actual \(25,5\), the complete bad signs for
\(a=1,2,3,4\) are \((- ,+,+,-)\), computed in the
real quotient with inversion of \(V\), without
splitting the cyclotomic factor into roots.
The total sign is -1 for all four (the degree-prime
weight is a unit). Thus **the adaptive choice
\(a=2\) leaves a negative outside product** even
though \(a=1\) is completely absorbed there.
This gives an independent private-valuation
existence certificate at that degree (already
known nonsquare). The general next problem is
to show the actual outside parity support cannot
annihilate all these unit characters, or replace
them by an invariant that detects such silent
support. It is not proved that one of the
invertible exponents always works.

## Verification and scope

Replay `python3 Yamamura/Research/check_quotient_angular_sign.py`.
A sign engine receives the Smith basis; the
checker independently constructs it from
quadratic-order lattices. It compares the exact
formula with full permutation cycle enumeration
on 403 odd quotient-ring controls and 72 general
odd abelian group controls, including repeated
and nonuniform Smith factors. It also replays
the scalar contact blocks at 43 and 811 from
the actual coefficient checker, solves 120 exact
modular lattice congruences where the normalizing
ideal shares the quotient's primes, and verifies
the complete mask at actual \(25,5\). The general
ideal construction is written, not an implemented
full arbitrary-degree collision-index controller.

### Direct limit of the adaptive step

In the actual degree \(21883475^2\), the sole
stationary contact at \(p=461\) is a depth-one
root of order 5, but all four nonzero exponent
markers are squares. Thus even the full angular
family can miss a *specified actual* private
odd witness. This is independently replayed in
the [failure note](../failures/angular-sign-exhausted-at-25.md).
It is not a global no-witness example; the odd
valuation at 461 itself proves nonsquareness.

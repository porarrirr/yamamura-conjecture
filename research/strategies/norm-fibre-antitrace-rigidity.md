# Rigidity of the quadratic norm-fibre anti-trace

Mathematical exploration for #1, target/strict-Q3 odd squares. This is a
constraint on the cancellation detector of #841, not a new proof of the
pointwise nonsquareness claim. It covers *all* same-norm changes, not just
products of independently conjugated cyclotomic packets.

## Exact norm comparison

Let K/Q be a number field, F=K(t) quadratic with t²=d and σ(t)=-t.
Fix D in Q×. For B in F× with Bσ(B)=D define R(B)=t(B-σ(B)) and
S(B)=N_{K/Q}(R(B)), only when B is not σ-invariant. At every rational
place p, the anti-trace probe is (D,S(B))_p (quadratic Hilbert symbol).

For any other B' with the same norm and nonzero anti-trace there is
V=x+yt in F× such that B'=B V/σ(V). In fact, C=B'/B has norm 1,
and V=1+C works unless C=-1, in which case V=t works. Then

    (D,S(B'))_p = (D,S(B))_p · (D,N_{F/Q}(V))_p                 (1)

at *every* rational place, with no assumptions on splitting, valuations
or ties. In particular if D is nonsquare in K and one probe is trivial,
the whole family of corrected words is *exactly* the family of rational
norm-character words (D,N_{F/Q}(V))_p. Conversely every V is allowed in
that case, since a σ-invariant B' would have square norm in K.

Proof: write B=a+bt, B'=a'+b't, and U=N_{F/K}V=x²-dy². Expanding
B'=BV²/U gives b'U=b(x²+dy²)+2axy and

    (b'/b) U = (x+(a/b)y)² - D(y/b)².                           (2)

The right side is nonzero by the hypotheses. If D is nonsquare in K,
it is the relative norm of x+(a/b)y+(y/b)√D from K(√D) to K.
By the tower law in the two towers through K and Q(√D), its absolute
norm is a norm from Q(√D). The left side has absolute norm
(S(B')/S(B)) N_{F/Q}V. Therefore it pairs trivially with D at every
place, giving (1) by bilinearity. If D is square in K but nonsquare in
Q, Q(√D) embeds in K, so S(B), S(B') and N_{F/Q}V are all norms from
Q(√D) anyway. If D is square in Q, all three symbols are trivial.
This proof uses the norm characterization of the quadratic Hilbert
symbol (e.g. [Voight, local Hilbert symbol](https://jvoight.github.io/articles/quatalgs-051919.pdf)).
Changing the nonzero anti-invariant t to ct for c in K× also only
multiplies the probe by (D,N_{K/Q}c)_p. None of these changes introduces
a new layer-sensitive transfer.

## Actual three-factor obstruction, with and without a contact

Use n=165²=27225 in strict Q3, F generated over Q by t1²=-3, t2²=5,
t3²=-11, and K fixed by flipping all three radicals. The reference
packet product is the one in #841, with D the positive integral
critical resultant of L F_n, L=lcm(1,...,n). It has the discriminant's
rational squareclass. At p=181, p∤n and all three radicals split.
The full stationary gcd is X-132, of order 3, and the single divided
critical digit of pF_n is 73 mod 181, so v_181(D)=1. In particular D
is nonsquare in K and all the anti-traces here are defined.

The nonproduct V=1+t1+t2+t3 has N_{F/Q}V=2^8·199. A direct product in
the split completions at 181 gives a nonsquare product of V/σ(V)
over the four preferred corners, independently of (2). By (1) and
the all-place collapse of #841, the new anti-trace does detect the
181 singleton. But it also gives a negative bit at 199, where
v_199(D)=0. Namely for e=199, eF_n≡H^e mod 199 with
H=Σ_{j=1}^{136} X^j/j; the critical resultant for eF_n is 134 mod
199, a nonzero quadratic nonresidue (the L/e scaling is an even
power). Thus 199 has no stationary contact and gives exactly the
ordinary sign (D,199)_199=-1. It is already a genuine angular
nonsquare, not an odd valuation. The negative sign at 181 is
therefore not evidence from reciprocity for a *second odd depth*:
199 alone can supply the other negative bit. No claim is made that
these are the only two negative bits. The twist is not constructed
or selected assuming the target theorem.

Exact arithmetic replay:
```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_norm_fibre_antitrace.py
```
Lean 4.36 verifies the coefficient identity (2) and two scalar
Hilbert-90 steps; the norm tower argument and Hilbert-symbol
deduction are written proofs, not kernel-checked claims. The actual
finite-field resultant and divided critical digit are computed by
the Python checker, not represented as Lean theorems.

## Remaining obligation

For prescribed strict-Q3 s² with at least three distinct prime
divisors, same-diagonal twists at best reduce witness isolation to
a rational norm-character argument. That argument still needs a
choice of V with controlled support and an unbalanced sign.
Neither tameness nor absence of harmonic contacts ensures that
support control. To carry new layer data, change the projection
itself (e.g. compare genuinely different quadratic norm equations
before descent), or prove a separate pointwise rational-witness
selector using the actual critical values. No obstruction here
rules out those routes.

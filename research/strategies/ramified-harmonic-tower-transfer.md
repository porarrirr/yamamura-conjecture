# Ramified harmonic-tower square-class transfer

Refs #1 (target, exploration), #10, #14, #15, #21. Primary role:
mathematical research. Prose proof candidate; finite-field complete-block inverse cancellation is Lean verified, while ramified transfer is not.
This extends #10 beyond p>d and its valuation-one assumption, and #15's
harmonic-cluster lemma beyond the assumption that every nonidentity
unramified root is a unit. In particular it handles simultaneous singular
unramified roots, both valuation and normalized unit, in a single bounded
base-degree computation.

## Claim

Let p be an odd prime, d>=1 odd, p∤d, a>=1, n=d p^a, h=floor(log_p d),
e=a+h, q=p^a, A=p^e F_n, G_j=1+X+...+X^(j-1).
Write H_d(X)=sum_{k=1}^d X^k/k and define

    B = p^h H_d + [a=1] p^(h+1),
    T = Res(G_d,B), C = B(1).

All these polynomials are p-integral. Suppose for every d-th root
omega in an algebraic closure of Q_p that v_p(B(omega))<=h+1.
In particular, the following computable sufficient condition implies this:
T,C nonzero and v_p(T)<=h+1 and v_p(C)<=h+1.

Put u=v_p(T), w=v_p(C), U=T/p^u, W=C/p^w. Then R=Res(G_n,A)
is nonzero and

    v_p(R) = q u + (q-1) w,
    R / p^(q u+(q-1) w) = U^q W^(q-1) mod p.

In particular [R]=[T] in Q_p^*/Q_p^{*2}, since q is odd.
If n≡1 mod4, [disc(F_n)]=[nT]. For d an odd square and a=2k>=2
the square class of the discriminant is therefore exactly [T], independent
of k. Here B=p^h H_d, not p^h F_d (the latter would incorrectly retain
a constant term at precision h+1).

## Proof

Work with the normalized extension of v_p to a finite splitting field
containing the n-th roots of unity. Each n-th root is uniquely
z=omega xi with omega^d=1, xi^q=1. The omega lie in an unramified
extension (p∤d), and xi reduces to 1 in the residue field. Split the
coefficients of A by the valuation of the index. The indices divisible by
p^a give precisely p^h H_d(omega^q). The constant p^(a+h) is included
in B when a=1 and otherwise has valuation at least h+2. The only
remaining layer below h+2 has the form

    p^(h+1) S(z),
    S(z) = sum_{1<=j<=dp, p∤j} z^(p^(a-1) j)/j.

All remaining terms have valuation >=h+2. In the residue field, write
j=lp+r with 0<=l<d, 1<=r<p. Then

    bar S(z)
       = (sum_{r=1}^{p-1} bar(omega)^(p^(a-1)r)/r)
         (sum_{l=0}^{d-1} bar(omega)^(ql)).

If omega!=1, bar(omega)^q!=1 because the reduction of d-th roots
is injective and raising to q permutes them. The second factor vanishes.
If omega=1, the first factor is sum r^(-1)=0 in F_p (p odd). This inverse cancellation is kernel-checked in `Yamamura.Research.HarmonicFiniteField`; the residue-block decomposition is not.
Thus v_p(S(z))>0, without incorrectly asserting an integral lower
bound in a ramified field. We have the strict estimate

    v_p(A(omega xi)-B(omega^q)) > h+1.

By the hypothesis, the quotient A(omega xi)/B(omega^q) is a unit
reducing to 1. Multiplying over all n-th roots except 1 and using
monicity of G_n, the fact that omega -> omega^q permutes d-th roots,
and the excluded pair (1,1), gives

    R / (T^q C^(q-1)) in 1+p Z_p.

Indeed this ratio belongs to Q_p, and its reduction is 1 in the
splitting field, so its rational p-adic valuation after subtracting 1
is at least 1. This proves the valuation and normalized unit identities.
Hensel's lemma makes the ratio a square since p is odd. The sufficient
condition follows because all root valuations are nonnegative, and
their sum over nonidentity roots is u. Finally F_n'=G_n and lc(F_n)=1/n,
so disc(F_n)=(-1)^(n(n-1)/2) n p^(-e(n-1)) R. For odd n the
denominator power is a square. QED (prose).

## New ramified singular square tower

Take d=25,p=11,h=1,a=2k>=2. Mod 11, B=11 H_25 reduces to
(X+X^2/2)^11. Its only nonzero root is -2, of order 5, which divides
25. The reduction of G_25 is separable since 11∤25, so exactly one
nonidentity root omega can have positive valuation. Its residue is -2.
The derivative B'=11 G_25 is divisible by 11 coefficientwise, so
B(omega)≡B(-2) mod 121. Exact finite rational arithmetic gives

    B(-2) mod 121 = 44,
    B(1) mod 121 = 62,
    Res(G_25,B) mod 121 = 77.

Thus u=1,w=0 and all individual valuations satisfy the hypothesis.
For every integer k>=1,

    n=25*11^(2k),
    v_11(disc(F_n))=2k-(2k+1)(n-1)+11^(2k),

which is odd. Therefore all these odd square degrees have nonsquare
discriminant. With the published alternating-group containment, this
proves the corresponding Yamamura instances (literature dependency,
not formalized here). Irrationality of log_2(11) implies infinitely
many k lie in the difficult third dyadic quarter, with density
log_2(7/6) among the exponents. This extends #21's n=25 singular witness
to ramified primes, and differs from #15's d=4489 family.
The base criterion also permits valuation 2,...,h+1 (when h>=1)
and multiple nonidentity singular roots when the per-root bound holds.

## Verification and limits

Replay: python3 Yamamura/Research/ramified_harmonic_tower.py
Python 3.13.5. 41 direct modular quotient multiplication determinants
for n<=101 (odd n, p in {3,5,7,11,13}, a in {1,2,3}, n=d p^a
with p∤d) matched predicted exact valuation and normalized unit;
8 singular cases, 1 base excluded by the sufficient bound.
Additional independent full-degree determinant n=275 gives
u=1,w=0,V=11, normalized unit 7 (a=1). Exact rational SymPy 1.14.0
resultant at base d=25 independently gives residue 77 mod121;
scalar residues 44 and 62 checked as above. Python replay took
2.36 seconds, peak RSS 98568 KB. No direct degree-3025 determinant
is claimed: that degree follows from the prose argument and base data.

Excluded control d=7,p=11,a>=2: the sufficient bound fails because
H_7(1)=363/140 has v_11=2>h+1=1. The theorem does not claim the
transfer in such cases. This is not a counterexample to the target.

The remaining mathematical obstacle is arbitrary odd square degrees:
the theorem gives a test for p dividing the degree and cannot settle
prime squares by itself (d=1 yields a square normalized resultant).
Deep singular roots beyond h+1 require #15's exact norm analysis or
additional cancellation. No claim of universal prime coverage.

Lean/lake unavailable locally. Lean 4.36, cache, standard unit tests
and verify.py NOT RUN. First unresolved formal obligation: the
complete-block coefficient identity in the residue field, followed by
the strict valuation inequality in a ramified extension and monic
resultant root product. Next:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
No formal declaration or linked edge claimed. Target and route unchanged.

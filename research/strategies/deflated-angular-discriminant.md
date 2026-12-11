# Deflating tame critical double roots converts angular sign into Frobenius parity

Refs #1, #11, #24, #54, #64, #645, #663 and #667–#669.
This is a local structural criterion at actual degrees, not
a proof that any specified prime square has such a prime.

## Exact regular resultant at p>n

Let n>1 be odd, p>n prime, and reduce the actual F_n
modulo p. Set S=S_n=F_n', D=gcd(F_n,S), m=deg D,
S₀=S/D, and G=F_n/D² in F_p[X]. Here S is squarefree
and does not vanish at X=1. The common roots of F_n and
S are exactly double: derivative multiplicity is one
and p>n rules out a wild derivative degeneracy. Thus
G is squarefree and coprime to D. Write d=n−2m, odd,
and let P be the product of the roots of D, with
empty products interpreted as 1.

The regular resultant needed after removing all critical
depths is R=Res(S₀,F_n). For m>0, its exact value is

    R = (-1)^((n−1)/2) · n^(m−1) · disc(G) · Res(S₀,D)^2
        / (2^m P D(1) Res(D,D')^2).                         (1)

In particular in the actual odd-square case its quadratic
character is precisely that of 2^m D(1) disc(G). The formula
does **not** assume the singular roots split modulo p.

Proof: F_n=D²G and S₀=2D'G+D G', so multiplication gives
R=Res(S₀,D)^2 Res(S₀,G). At the zeros of G, S₀=D G';
both polynomials have degree n−m−1, so evaluation of
resultants (including the leading coefficient of G)
gives Res(G,S₀)=Res(G,D)Res(G,G'). Swapping the first
two arguments as needed produces sign
(-1)^((n−1−m)d+md)=1. Next at a root x of D,

    2 D'(x)^2 G(x) = F_n''(x)=S'(x)=n/[x(x−1)].

The product gives Res(D,G) exactly, with
∏(x−1)=(-1)^m D(1). Finally
Res(G,G')=(-1)^(d(d−1)/2) disc(G)/n. The two signs
combine to (-1)^((n−1)/2), proving (1). The product P
is rational in F_p and belongs to the odd-order torsion
group, hence is a square. For m=0 simply use the ordinary
discriminant identity; the regular factor has the same
interpretation without any singular digits.

For each irreducible factor h of D choose a root x in its
residue field of degree d_h and the unramified lift
w with w^n=1. Write F_n(w)=p^(v_h) u_h, with v_h>0
and u_h a unit. The discriminant valuation is exactly
V=Σ_h d_h v_h. Up to a square, its divided angular unit
in F_p is

    [ (2n)^m D(1) · disc(G) · Π_h Norm(u_h mod p) ].           (2)

This includes arbitrary positive depths and follows by
factoring Res(S,F_n) over the unramified critical field.
The factor (-1)^((n−1)/2) in (1) cancels the exact sign
in disc(F_n)=(-1)^((n−1)/2)n Res(S,F_n).
It applies regardless of whether the valuation is even.

The character of disc(G) is the sign of Frobenius on the
simple residual roots: a Vandermonde square root is
multiplied under Frobenius by exactly the permutation
sign, and the leading-coefficient contribution is square.
Equivalently it is (-1)^(d−r), where r is the number of
irreducible factors of G. Thus the regular angular word
has been replaced by residual factor parity plus the
single value D(1), not by the labels of the critical
roots. In the two split-root case with n square, (2)
reduces to the character of
disc(G) (x−1)(y−1) u_x u_y. This gives an exact
test for a putative fully split top pair, but neither
proves its existence nor determines residual parity
from the opposite quadratic labels.

## Tame lower-band analogue

For p≤n, p∤n, the leading word of p^e F_n is H_b^(p^e).
Take D=gcd(H_b,S_n) squarefree, S₀=S_n/D and J=H_b/D.
Differentiating S_n=D S₀ and evaluating on D gives
S₀(x)=S_n'(x)/D'(x). The same product and swapped
resultant sign give the exact identity

    Res(S₀,H_b) =
      n^m Res(S₀,J)/(P D(1) Res(D,D')).

It holds also when H_b has further multiplicity on D,
since those roots are absent from S₀. Over F_p the
resultant of the p^e-th power does not change the
regular residue. To evaluate the smaller resultant it
is enough to reduce X^n−1 modulo (X−1)D H_b and
divide by (X−1)D; no degree-n polynomial is needed.
This step does not replace the remaining low-band
factor J by a discriminant (the derivative is
different below the degree).

## Exact checks and a narrower all-prime exclusion

The deflation checker compares (1) exactly, not just
up to squares, and independently tests Frobenius parity
by factorization of small deflated examples. It checks
the lifted units via stationary mod-p² remainder, with
no assumption that D splits. Controls include actual
n=21,p=41 with a nonsplit quadratic critical factor,
actual n=25,p=31 with two split *lower* roots, and the
shifted top pair at n=79²,p=37447 from #663. The tame
lower-band checks include the actual singular pair
at n=81305²,p=71 from #645, with a small modular
polynomial even though the degree exceeds 6 billion.
A further shift to constant 599158352 leaves the same
two upper residues as #663, but their actual depths
become (2,1); the normalized original and deflated
words are 36570 and 26970, with the same character.
This is a shifted control of (2) beyond uniform
depth one, not an actual primitive top pair.

Separately we computed the **actual top conductor's**
projection to the quadratic subfield of Q(ζ_(q²))
for strict-Q3 q=5,7,29,41,59, using the kernel
convolution of #663 and both orientations of its
integral Gaussian-period basis. Its coefficient
content is exactly 1 in all five. The real cases
(q≡1 mod4) require the basis change because q−1
is itself a quadratic residue, unlike the
imaginary convention. The standalone checker
independently compares the entire projection mod
three primes via direct, nonstaged conjugate products.

Consequently in these five concrete degrees, at
**every** rational prime, both quadratic places
cannot be active inside the top packet. Nor can
an inert prime divide that packet's norm: either
would make its actual quadratic projection
divisible by p. In the split sector this excludes
an opposite-label top pair, **not** two roots in a
single label, and does not exclude a lower/top
collision. This all-prime conclusion is entirely
separate from the optional finite fully split scan.

The targeted counterexample search did not produce an
actual top pair: the completed scopes were all 53 split
probes at strict-Q3 prime roots q≤330 with
k∈{4,6,10,12,16,18,22,24,28,30}, and all 18 strict-Q3
prime roots q≤2400 with p=4q²+1 prime. Both scopes used
the complete nonidentity gcd, not random root samples.
The latter had four singular instances, all with exactly
one root. These are finite negative searches, not a
uniform exclusion. Run the first with --scan 330 and
the second with --scan 2400 --strides 4 (the large
scope took about 312 s on the cloud machine).

## Replay and outstanding goal

    python3 Yamamura/Research/check_deflated_angular_discriminant.py
    python3 Yamamura/Research/check_primitive_top_content.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the deflated derivative, second-derivative evaluation,
odd torsion square, and sign arithmetic. The resultant descent,
Frobenius argument and normalization are written proofs,
and tested by the two independent arithmetic interfaces.

Remaining: either exclude actual opposite-label top
support uniformly, or show a private/ angular rescue even
when the top support is paired; the local formula does not
choose a prime or prove a uniform residual parity.

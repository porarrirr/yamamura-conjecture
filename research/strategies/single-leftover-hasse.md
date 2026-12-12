# Exact maximal-proper-contact Hasse formula and a genuine Band-4 local match

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651488431); specializes #765 and complements #759, #760, #778, #779. This is a calculation on an actual local sector, not a claim about the entire collision set or a resolution of the Q3 conjecture.

## One leftover root

Let n be an odd square, p≤n an odd prime not dividing n,
R=p^a its largest power at most n, and b=floor(n/R). Set
`P_b(X)=1+X/2+...+X^(b−1)/b`, and G=(X^n−1)/(X−1).
The reduction of p^a F_n is (X P_b)^(p^a) modulo p,
up to the harmless normalization unit for different clearings.
Let g=gcd(G,P_b), w=G/g. Assume the actual full local
determinant is square, every contact depth is odd, and
deg g=b−2>0, so b is even and the factorization has exactly
one leftover root γ:
```
P_b(X) = g(X)(X−γ)/b.
```
All quantities here are in F_p, and γ is rational and
nonzero. For the ordinary case γ≠1 and g(γ)≠0, the exact
old Hasse pair is
```
U: χ_p((b^n+1) P_b(1) P_b′(γ)),
V: χ_p((b^n+1) b (1−γ) P_b′(γ)).
```
The pairs include nonsplit contact factors: no split-root
hypothesis on g is used. In this case the numerators are
nonzero. The two boundary cases, expressed as
((χ_p(g(1)w(γ)),χ_p(w(γ)))), are computed by
```
γ=1:  w(1)=n/g(1), so U=+ and V=χ_p(g(1)).
g(γ)=0:  w(γ)=n/[γ(γ−1)g′(γ)].
```
In the latter boundary γ is nonidentity, g′(γ)≠0 by
tameness, and no quotient by a vanishing (P_b') is used.

For the proof, #765 with locally square determinant
and all depths odd gives the pair (χ_p(operatorname{Res}
(w,B/g))·(χ_p(g(1)),1)). The Frobenius exponent (p^a)
is odd; redundant factors (g^{p^a-1}) are squares on w,
so the character is computed using (X P_b/g) instead.
The unit (1/b) contributes a square since deg w is even;
the X factor contributes a product of odd-order roots and
hence is a square. Thus the remaining character is
(χ_p(w(γ))). The product of all roots of (P_b) is
((-1)^{b-1}b=-b). Each geometric contact root has n-th
power 1, so γ^n=−b^n. Consequently
[
w(gamma)=rac{b^n+1}{(1-gamma)g(gamma)},quad
g(gamma)=bP_b'(gamma),quad
g(1)=rac{bP_b(1)}{1-gamma}.
]
Taking characters proves the formula. The exceptional
evaluations use (G(1)=n) or the derivative of G at a
tame monic contact. If there are even contact depths, use
the even-depth factor from #765 instead of asserting these
two odd-depth signs.

## A genuine strict-Q3 Band-4 (−,+) pair

For b=4 put (P=12P_4=3X^3+4X^2+6X+12).
The first sign in the ordinary case is just
(χ_p((4^n+1)P'(γ))).
At actual n=1315485²=1730500785225 and p=811:
- a=4, floor(n/811³)=3244, strict Q3, p∤n.
- The complete contact factor is (X−558)(X−618), and
  the only leftover root is γ=715. The three exact orders
  are 135,405,810.
- Both contact depths are one with divided p² digits
  623 and 654. The actual regular resultant unit is
  741 via the separate short geometric remainder; the
  full normalized unit is 308, square mod 811.
- (4^n+1=2mod811), (P'(715)=271mod811),
  (g(1)=616) (nonsquare), (w(715)=276) (square).
  Thus the two local Hasse signs are **(−,+)**.
- There is a separate nonsquare witness at 7 in Band 2:
  floor(n/7^14)=2, and the normalized squareclass unit
  is (2^n+1)/3=3 mod7, a nonresidue. Indeed the product
  of 1+z/2 over all n-th roots is (2^n+1)/2^n; remove
  the identity and discard the square 2^(n−1).

The other genuine Band-4 anchor of #765 at p=331 has
(+ ,−); the new anchor has precisely the signs in the
user's open simultaneous condition, but just at one
collision place.

### Infinitely many genuine returns with this independent witness
Let (n_t=n_0·11^{2t}) for the displayed (n_0).
Require (t) a multiple of the order of 11² modulo
(L=operatorname{lcm}(811·810,7·6)). This preserves
n mod 811 and 810 (the contact factor and the regular
resultant) and n mod 6 (the Band-2 unit at 7).
At 811 the first two normalized digits depend only on
the unchanged contact roots and floor(n/811^(a−1));
the constant term vanishes at precision 811² because
a≥2. Ask that the fraction parts of log₂ n_t, log₈₁₁ n_t,
and log₇ n_t stay in the same open Q3, digit-3244,
and Band-2 windows respectively. The starting n₀
is interior to each: it meets strict Q3 and is not
divisible by either 811 or 7. Simultaneous returns of a
fixed circle rotation on a compact torus to any
neighborhood of the identity occur arbitrarily late.
This gives infinitely many actual strict-Q3 odd squares
with the same local (−,+) square collision at 811 and
the independent full witness at 7. It asserts nothing
about other collisions at those degrees.

## Verification
Run `python3 Yamamura/Research/check_single_leftover_hasse.py`
and `python3 scripts/verify.py`. 154 independent finite-field
resultant controls include split/nonsplit factors, ordinary,
identity and repeated leftover cases. Actual local checks
use a short geometric remainder independent of the scalar
substitution, direct p² divided digits and the external
Band-2 witness. Lean verifies the scalar algebra and
character values; local Hasse transfer and the recurrence
proof are written mathematics.

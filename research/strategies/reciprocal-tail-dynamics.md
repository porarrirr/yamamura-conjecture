# Reciprocal-tail dynamics and an integral norm obstruction

Refs #1 (target, exploration), #2, #46, #71; distinct from the fixed-small-band exterior determinant in #75. Primary role: mathematical research; algebraic factor/trace identities are Lean verified, while norm/dynamics arguments are not. No change to Target, Result, proof graph or active route.

## 1. Tail reversal for every near-last band

Let p be an odd prime, 2<=r<=p-1, H_m(X)=sum_(k=1)^m X^k/k in F_p[X], m=p-r. The full finite logarithm L=H_(p-1) satisfies L(X)+X^p L(1/X)=0 by k -> p-k. Consequently
    H_m(X)+X^p H_m(1/X) = H_(r-1)(X)+X^p H_(r-1)(1/X).
Let alpha be a nonzero root of H_m whose inverse is also a root. Then either both tail values H_(r-1)(alpha), H_(r-1)(alpha^-1) vanish, or
    alpha^p=R(alpha), R(X)=-X^(r-1) H_(r-1)(X)/(X^(r-1)H_(r-1)(1/X)).
Both values cannot have exactly one zero. In the nonexceptional case all Frobenius conjugates are reciprocal common roots with nonzero denominator, hence alpha^(p^j)=R^j(alpha) for all j>=1. Here R^j denotes composition. After cancellation R has degree between r and 2r-2: its numerator has a zero of order r at 0 and the denominator is nonzero there. Multiplicativity of the degree of nonconstant rational maps on P^1 gives degree at most (2r-2)^j and at least r^j. Therefore R^j(X)=1/X is not an identity and has at most (2r-2)^j+1 affine solutions, by clearing denominators. This bounds the number of nonexceptional reciprocal common roots with alpha^(p^j)=alpha^-1, independently of p for fixed r,j. The exceptional common-tail zeros must be checked separately.

## 2. Integral norm excludes reciprocal singular orders in band p-3

Assume p>=5 and r=3. The map is R(X)=-X^3(X+2)/(2X+1). Simultaneous tail zeros are impossible: the two possible nonzero roots are -2 and -1/2, distinct for p!=3. Suppose alpha has odd order h>1, p coprime to h, and H_(p-3)(alpha)=0. Write f=ord_h(p), I=phi(h)/f, u=p mod h (1<=u<h). If -1 belongs to <p> modulo h, alpha^-1 is a Frobenius conjugate. Thus alpha is a root of
    P_(h,u)(X)=X^4+2X^3+2X^(u+1)+X^u.
The integer N=Res(Phi_h,P_(h,u)) is NONZERO under these assumptions. Proof: if a complex primitive hth root z satisfied P(z)=0, reduce modulo a prime above 2 in Z[z]. Odd-order roots of unity retain exact order: reduction of the factorization of X^h-1 has distinct roots because h is odd and all roots are units. The reduced equation is z^u=z^4, implying h divides u-4 in characteristic zero. Substitution gives P(z)=2z^3(z^2+z+1)=0, hence h=3 and u=1 mod 3, contradicting the inversion assumption. This proves nonvanishing, not just a numerical bound.

In characteristic p, Phi_h has distinct roots and the orbit of alpha has f elements, so the multiplication-by-P matrix on Z[X]/Phi_h has nullity at least f modulo p. Its integer determinant N is divisible by p^f (e.g. Smith normal form). Since each complex root has absolute value 1, |P(z)|<=6, hence
    p^f <= |N| <= 6^phi(h), i.e. p <= 6^I.
In particular for p>=7 and I=1 no such singular root exists; for p>36 this also excludes I=2. The conclusion is independent of the magnitude of h. Also u=4 mod h forces P(alpha)=2alpha^3(alpha^2+alpha+1), excluding every h!=3 directly. For h=3 with inversion, u=2, and P(alpha)=3, so h=3 is always excluded at p>=5.

A supplementary exact degree-two obstruction: if alpha^p=alpha^-1, then multiplying the relation by alpha gives
    (alpha+1)(alpha^4+alpha^3-alpha^2+alpha+1)=0.
Odd order rules out -1; t=alpha+alpha^-1 in F_p satisfies t^2+t-3=0. Thus if 13 is a quadratic nonresidue mod p, no degree-two reciprocal singularity exists. This only excludes such singularities, not higher degree. The rational-map degree bound gives at most 4^j+1 reciprocal common roots with p^j acting by inversion.

## 3. Exact nonsingularity criterion for the discriminant

Let n=1 mod 4, p>=5, n=p^a d with p not dividing d, e>=1, and (p-3)p^e<=n<(p-2)p^e. Put G_d=(X^d-1)/(X-1). Every possible nontrivial singular root of H_(p-3) has odd order h>1 dividing d and f=ord_h(p)<=p-4 (divide H by X). Suppose that for every such degree-eligible divisor h either h=3 with inversion, or -1 in <p> mod h and p>6^(phi(h)/f). Then Res(G_d,H_(p-3)) != 0. One can add the degree-two nonresidue-13 criterion above, or u=4 exclusion; these were not needed in the scan.

Indeed the leading coefficient layer A=p^e F_n reduces to H_(p-3)^(p^e) modulo p, and G_n reduces to (X-1)^(p^a-1) G_d^(p^a). Here H_(p-3)(1)=3/2 mod p, a unit. Multiplicativity and Frobenius on the base field give
    Res(G_n,A) = (3/2)^(p^a-1) Res(G_d,H_(p-3)) mod p.
The extra factor is a nonzero square. Since n=1 mod 4, D_n=n Res(G_n,F_n); therefore v_p(D_n)=a-e(n-1), and the normalized unit has squareclass d Res(G_d,H_(p-3)) mod p. A odd or a nonsquare unit proves D_n nonsquare. For odd square d and even a, the local test is exactly the Legendre symbol of the finite resultant.

To compute that resultant without polynomials of degree d, set B=H_(p-3)/X. Since G_d is monic of even degree and G_d(0)=1, Res(G_d,H)=Res(B,G_d)=Res(B,X^d-1)/Res(B,X-1). The denominator is nonzero. Compute X^d modulo B by binary exponentiation; when reducing the second resultant argument, include the appropriate power of lc(B).

Four certified seeds (p,s,d=s^2,resultant mod p):
    11,1137,1292769,7
    13,535,286225,5
    17,265,70225,10
    151,1837,3374569,113
All four residues are nonzero quadratic nonresidues, and each seed has positive e in the band p-3. Multiplying d by p^(2k) preserves the band and d, so for every k>=0 the degree d*p^(2k) has nonsquare discriminant. Example (p,s)=(17,265): s=5*53; only order 5 is degree-eligible, with f=4 and I=1, so the new integral obstruction excludes it. These are certified families, not claimed disjoint from previously known local witnesses.

## 4. Exact replay and remaining gap

Run python3 Yamamura/Research/reciprocal_tail_dynamics.py (Python 3.13.5, SymPy 1.14.0). For odd s=3..3001 and primes 5<=p<170, p not dividing s, filter to the band p-3 and the criterion with at least one degree-eligible divisor: 44 pairs, all nonsingular; 23 nonresidue witnesses. 380 independent direct SymPy resultant comparisons (odd d=1..81, primes 5<=p<40, p not dividing d) and five independent geometric-sum compressed seed comparisons passed, including a square-unit control (p,s)=(47,2151). Scanning every prime 5<=p<502 by gcd(B,reverse(B)), factoring and testing the exact multiplicative order of each inverse-stable even-degree factor found no odd-order reciprocal singular factor. This is a finite search only; it is NOT a proof of universal reciprocal exclusion. Combined replay 6.07 s, 131788 KiB peak RSS (local Python).

Lean/lake/elan absent, git ls-remote failed DNS. Lean, cache, repo unit tests and verify.py NOT RUN. `Yamamura.Research.ReciprocalTailDynamics` kernel-checks only the algebraic factor/trace identities, not the integral norm or full discriminant theorem. First unresolved formal goal: reduction of odd-order cyclotomic roots modulo 2 preserves order, and determinant divisibility by p^f via reduction nullity. Next commands:
    lake exe cache get
    lake env lean Yamamura/Research/ReciprocalTailDynamics.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The obstacle remains pointwise existence of a nonsquare local witness for every degree. Inversion is not automatic, and index I may be large; the norm bound is only a sufficient exclusion. Next try sharpening the norm using exact cyclotomic resultants and testing whether reciprocal odd-order singular factors in this band actually exist beyond the finite scan. No formal/linked graph entries or endpoint are claimed.

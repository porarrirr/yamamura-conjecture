# Fermat-quotient cuts and odd-order collision exclusion for prime squares

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544355872; #69/#75/#94/#235/#239/#251/#253/#254/#255/#256/#260/#267/#276/#283/#284/#288–#291. Role: mathematical research. Prose proof candidates, no formal promotion. The support exclusion below is a specialization of #69/#251/#253, not a novelty claim. The new delta is its combination with explicit ramified norm congruences and an independent necessary repeated-prime condition under global squareness.

## 1. Notation and actual norm congruences

Let q be an odd prime, n=q², L=lcm(1,...,n), u=L/q², A=L F_n, and R_d=Res(Phi_d,A) for d=q,q². These are positive odd integers: complex conjugation pairs each evaluation, and A mod 2 is a nonzero monomial. The normalized discriminant has squareclass [R_q R_(q²)] (see #235/#151); the omitted scalar n L^(1-n) is a rational square.

Work over Z_(q). Put C=q² F_n. At an arbitrary primitive q-th root eta, the leading term is 1, and
    C(eta)=1+q H_(q-1)+q²(1+sum_(1<=j<q², q∤j) eta^j/j),
where H_(q-1)=sum_(i=1)^(q-1) 1/i. Since H_(q-1)=0 mod q (inversion permutes nonzero residues), C(eta)=1 mod q². For q>=5, H_(q-1)=0 mod q²: pairing i and q-i gives -q/i² modulo q², and the sum of inverse squares on a half-system is half the full sum, zero mod q. Also the nonmultiple sum in C vanishes mod q: each residue j=r mod q occurs q times and eta^j/j reduces to eta^r/r. Thus C(eta)=1+q² mod q³ for q>=5. All congruences are in the integral cyclotomic algebra (not merely its residue field). Taking the determinant norm gives
    R_q = u^(q-1) mod q²                 (all odd q),
    R_q = u^(q-1)(1-q²) mod q³          (q>=5).

At a primitive q²-th root z, put eta=z^q, K=Q(eta), E=Q(z). In the localized integer rings,
    C(z)=1+q h(eta)+q² B(z),
    h(Y)=sum_(i=1)^(q-1)Y^i/i,
    B(Z)=1+sum_(1<=j<q², q∤j) Z^j/j.
In the degree-q relative extension E/K, conjugation multiplies z by each q-th root of unity. Hence Tr_(E/K) B=q. Modulo q³ the relative product is
    N_(E/K) C(z)=(1+q h(eta))^q+q² Tr_(E/K) B
               =1+q² h(eta) mod q³.
Indeed the q² times trace term vanishes, cross terms with qh vanish, and binomial terms of order >=2 vanish (including q=3). Now Tr_(K/Q) h(eta)=-H_(q-1)=0 mod q, since the trace of every eta^i for 1<=i<q is -1. Taking the outer norm,
    R_(q²)=u^(q(q-1)) mod q³             (all odd q).
In particular q divides neither actual norm. These congruences are exact, not statements about auxiliary Phi_(2d)(2).

## 2. All prime support of the upper norm satisfies the q-Wieferich condition

For an odd prime p!=q, write f=ord_q(p). If p^f!=1 mod q² then ord_(q²)(p)=q f by the elementary lifting formula (or the kernel of reduction modulo q). Such a p cannot divide R_(q²).

For p<=n, let p^e be the largest p-power <=n, m=floor(n/p^e). Always m<q: if p<q then m<p<q, and if p>q then e=1 and m<q. Modulo p, A is a nonzero scalar times (X H_m(X))^(p^e), H_m=sum_(i=1)^m X^(i-1)/i. The nonzero roots therefore have minimal-polynomial degree at most m-1<q. A primitive q²-th root would have degree q f>=q, impossible.

For p>n, the #251 argument has a particularly short specialization. If a primitive q²-th root z were a zero of F_n modulo p, its orbit over F_p(z^q) has q elements and is the full fiber X^q=y=z^q. Write F_n by residue classes modulo q. For each 1<=r<q,
    B_r(Y)=sum_(h=0)^(q-1) Y^h/(qh+r)
must vanish at y, since the remainder on division by X^q-y is zero. Define the nonzero degree-(q-1) polynomial
    C0(Y)=sum_(h=0)^(q-1) Y^h/prod_(r=1)^(q-1)(qh+r)
and D=qY d/dY. For P_r(T)=prod_(1<=j<q,j!=r)(T+j), coefficientwise P_r(D)C0=B_r. The P_r are a basis of polynomials of degree <=q-2 by evaluation at -1,...,-(q-1). Thus D^i C0(y)=0 for 0<=i<=q-2. Also prod_(r=1)^(q-1)(D+r) C0=sum_(h=0)^(q-1)Y^h, which vanishes at y. Monicity now gives D^(q-1) C0(y)=0. Since y!=0 and p>q², triangular differentiation implies ordinary multiplicity at least q, contradicting degree q-1. This proves the support exclusion independently of the formal status of #251/#253. For p=2, A is monomial as above.

Consequently every prime p|R_(q²) satisfies p^(q-1)=1 mod q², because f divides q-1. Conversely p^(q-1)=1 mod q² implies p^f=1 mod q² since (q-1)/f is coprime to q. No assertion that all such primes actually occur.

## 3. A repeated-prime obstruction, and sufficient conditions independent of GRH

For q-coprime positive integers t define the Fermat quotient lambda_q(t)=(t^(q-1)-1)/q mod q. It is a homomorphism from multiplication to addition, by multiplying the expansions 1+q lambda_q(t) mod q². The exact lower norm congruence in section 1 gives
    lambda_q(R_q)=-lambda_q(u).
All prime factors of the upper norm have lambda_q(p)=0 by section 2.

**Theorem A (forced private repeated prime).** If lambda_q(u)!=0 and the actual discriminant is a rational square, there exists a prime p|R_q such that
    p^(q-1)!=1 mod q²,   p∤R_(q²),
    v_p(R_q)>0 is even,   q∤v_p(R_q).
Proof: write lambda_q(R_q)=sum_p v_p(R_q) lambda_q(p) in F_q. Since the sum is nonzero, at least one term is nonzero. The support exclusion shows this p cannot divide the upper norm. The global square assumption therefore forces its exponent to be even. Nonzero summand forces q∤v_p(R_q).

In particular the following is a sufficient theorem for EVERY odd prime q, including the hard dyadic quarter: if lambda_q(u)!=0 and every nonlift prime in R_q has either odd valuation or valuation divisible by q, then disc(F_(q²)) is nonsquare. A simpler hypothesis is squarefreeness of R_q outside the lift-prime set. This is a conditional theorem using an independent lower-factor repeated-divisor hypothesis, not a rephrasing of equality of the two squareclasses. It does not assume R_q is nonsquare; the conclusion proves nonsquareness of the full product.

**Theorem B (square-part test).** Write R_q=D W² with D squarefree and W positive. Under global squareness D divides the upper norm in support, hence lambda_q(D)=0 and
    2 lambda_q(W)=-lambda_q(u).
So a failure of this congruence proves nonsquareness of the full discriminant. In particular, lambda_q(u)!=0 and lambda_q(W)=0 suffice. This is weaker than knowing all private odd valuations, but does not require computing the upper norm or its squareclass. Another explicit sufficient hypothesis is lambda_q(u)!=0 and W²<2q+1: by Theorem A, a private p would have even valuation v, and the residue degree f=ord_q(p) divides v (the usual unramified cyclotomic norm formula). Then W²>=p^v>=p^f>=2q+1, since p^f is odd and 1 mod q. If f is odd the stronger W>=p^f>=2q+1 follows because v is even and divisible by f. The criterion is not asserted to hold for all q.

One can also strip all p<=n from R_q by exact valuation computations, obtaining V supported above n. If lambda_q(V)!=0 then the same proof forces, under global squareness, a nonlift p>n with even v and q∤v. In particular a square-part bound W_V<=n (or squarefreeness above n) then suffices, provided lambda_q(V)!=0. This formulation separates small-prime valuations and genuinely large repeated-prime obstructions.

The congruence lambda_q(u)!=0 alone does NOT prove nonsquareness: a private prime can contribute an even valuation, and multiplication by 2 is invertible in F_q. The higher mod-q³ norm congruences above also do not directly give a quadratic obstruction. These are odd-order norm constraints, not quadratic characters.

## 4. Safe-prime roots: no common odd-order support at or below the degree

For any p<=n, p!=q, dividing BOTH R_q and R_(q²), section 2 gives equal residue degrees f=ord_q(p)=ord_(q²)(p). The two cyclotomic Frobenius orbits are disjoint and nonzero roots of H_m, so 2f<=m-1. If f is odd then f>=3, since f=1 would require p=1 mod q², impossible for 1<p<=q². When e>=2, m>=2f+1 and p>m imply (2f+1)^3<q². These specialize the existing joint support budgets (#254/#255).

If q=2r+1 with r an odd prime, the only odd orders dividing q-1 are 1 and r. Both are impossible for common support p<=q²: the latter requires m-1>=2r=q-1, but m<q. Thus every common prime at or below the degree has even residue degree and contributes even valuation in each norm. In particular ANY prime p<=q² with odd valuation in either actual factor proves full discriminant nonsquareness, without a complementary determinant or upper-factor valuation computation. Under a global square, all odd valuations must be paired at primes p>q² satisfying the lift condition. This statement is unconditional but does not guarantee such a small odd valuation. The general support budgets alone were already known; the specialization is recorded to clarify the remaining safe-prime obligation.

## 5. Verification and remaining goals

Standalone exact Python 3.13.5 / SymPy 1.14.0 replay: 14 lower norm congruences, 4 upper norm congruences, 11 nonzero lcm quotients, 88 safe-root capacity controls, and the known hard-square q=5, p=11 actual private valuation (v_11(R_5)=1 and upper norm a unit). No new finite coverage claimed. The script computes actual modular resultants with reduced coefficient rows; no auxiliary seed substituted. An initial proposed mod-q³ lower congruence omitted the constant q² term; corrected to u^(q-1)(1-q²) and reran successfully. This is an arithmetic check, not kernel verification.

First formal goals: Fermat quotient multiplicativity and the q-local norm congruences in monic cyclotomic quotients, followed by #251's fiber proof and norm residue-degree divisibility. First unresolved mathematical goal: prove a universal contradiction to the forced private repeated valuations, or prove the sufficient hypotheses of section 3 on a new unconditional family; also treat lambda_q(u)=0. No proof of the full prime-square case or removal of the #283 5.346x analytic constant gap is claimed. This route avoids the analytic gap only when its independent arithmetic hypotheses hold.

Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareFermatQuotientCut`: kernel-reduced exact private-valuation controls, nonlifting modular exponent certificates, representative safe-root Wieferich certificates and capacity inequalities, safe-prime factorizations, and replay dimensions. Fermat-quotient multiplicativity, q-local cyclotomic norm congruences, the fiber support proof, and norm residue-degree divisibility remain unformalized. Local verification: PASS exact Python/SymPy replay (14 lower and 4 upper norm congruences, 11 nonzero lcm quotients, 88 safe-root capacity controls, one actual private valuation); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Draft PR under AGENTS.md. Replay:
    python3 Yamamura/Research/check_prime_square_fermat_cut.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
No Target/Result/graph/route/verifier changes.

## 6. Concurrent review through #306

After opening #307, reviewed #292–#306. In particular #305 independently proves the same modulo-q² normalization and aggregate Fermat-quotient test for the canonical square part; credit #305 for that overlap and its stronger odd-order Teichmüller kernel restriction. Section 3's square-part identity is an independent check, not a priority claim. #301 independently specializes the lifting exclusion and proves small common-support counting and conditional GRH mass bounds; section 4 is a safe-prime specialization of its underlying band budget, not a general improvement. #304 gives a stronger unconditional rank-two moving-window family, not claimed here. The narrower distinct contribution is the exact higher ramified norm congruences modulo q³, and the explicit forced even non-q-divisible private valuation and square-part size/restricted-squarefreeness corollaries of the shared test. They do not settle universal nonvanishing. #292/#293 concern ramified inflation families, #294/#296/#297 local-square obstructions, #295/#298/#303 nonsquare-degree analytics, #299 structural shell signs, #300/#302 composite-root towers, #306 weighted cyclic character support. No new universal prime-square theorem found.

## Lean mod-q3 input

`Yamamura.Research.FermatQuotientModCubeInput` kernel-checks the mod-`q³` inputs: `(q)³ = 0` in `ZMod q³`, the exact unit-product and unit-square expansions with quadratic correction `q²uv`, and the binomial valuation input `q ∣ C(q,2)` for odd `q`. The q-local determinant norm congruences, Fermat quotient multiplicativity assembly, and fiber/residue-degree lemmas remain unformalized.

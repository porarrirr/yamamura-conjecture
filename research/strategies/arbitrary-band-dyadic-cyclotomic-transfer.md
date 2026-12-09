# Arbitrary-band dyadic cyclotomic classes and periodic square towers

Status: mathematical proof candidate, not Lean-verified. Primary role: mathematical research; target/exploration, refs #1, #4, #72, #103, #164. The fixed target and graph are untouched. The new claim is a uniform formula for all odd cyclotomic indices (including composite ones), and a resultant-periodic transfer for arbitrary fixed harmonic bands and all fixed even powers. It does not give a witness for each prescribed degree. #72 gives a stronger specialized third-band exponent bound; #103 gives stronger all-exponent fourth-band families under its Frobenius conditions; #164 proves higher rank for the second band. No priority claim for those special cases.

## 1. Exact mod-8 formula

Let m>=1, Q=2^floor(log2 m), H_m(X)=sum_{j=1}^m X^j/j, A_m=Q H_m in Z_(2)[X]. For odd d>=1 define
N_d=Res(X^d-1,A_m), U_d=Res(Phi_d,A_m).
They are dyadic units since A_m reduces to X^Q mod 2. Put I=1_{2m>=3Q}, J=1_{4m>=7Q}, C=1+4I. Then
- N_1=A_m(1);
- N_d = C + 4*1_{Q>=4,d=3,J=0} (mod 8) for odd d>1.
- For m>=4, N_1 on the four consecutive quarters of [Q,2Q) is respectively 3,7,5,1 mod 8. For m=1,2,3 it is 1,3,1 respectively.
- For all odd d>1, U_d = (N_1 C)^|mu(d)| (N_3 C)^|mu(d/3)| mod 8, where the second exponent is zero if 3 does not divide d.

Proof: multiplication by X^Q on the rank-d quotient by X^d-1 has determinant 1 (odd d). After factoring this shift, multiplication by A_m is I_d+2M+4T modulo 8. M is the sum of shifts -Q/2 and, when I=1, +Q/2, with coefficients 1 and 1/3 respectively, if Q>=2; otherwise M=0. T for Q>=4 is the sum of the shifts -3Q/4,-Q/4,+Q/4,+3Q/4 which are present, with odd coefficients, with the positive shifts present when m>=5Q/4 and m>=7Q/4 respectively. Lower dyadic valuations contribute zero mod 8. For d>1 odd, tr M=0, tr(M²)=2d I/3, since d cannot divide a power of two. Only d=3 can divide a nonzero shift in T; the count is 1+J in that case. In the determinant expansion, terms of order at least three in 2M+4T vanish; the second elementary symmetric term of 2M is 4 sum_{i<j}(M_ii M_jj - M_ij M_ji), equal to -2 tr(M²) since tr M=0. Hence N_d=1+4 tr T-2 tr(M²) = C+4*1_{Q>=4,d=3,J=0} mod 8. For Q=1 there are no shifts and N_d=1. Substitution at X=1 gives the N_1 table. Finally N_d=prod_{e|d} U_e; Mobius inversion is valid in the mod-8 unit group (every element self-inverse). All N_e except e=1,3 equal C, and sum_{e|d} mu(d/e)=0 for d>1. This proves the primitive formula, also when d has many prime factors.

For example in the third quarter (Q>=4), C=N_1=5 and N_3=1: U_d=5 precisely when d=3t or 9t with t squarefree and coprime to 3; all other odd d>1 have U_d=1 mod 8. This locates exact pairwise cancellation of these detectable classes when 9|n. For the original Q F_n (rather than Q H_n), the constant Q vanishes mod 8 when Q>=8, so the same result applies factorwise to every odd n>=9. It does not imply that other factors are rational squares or that the indicated factors have disjoint odd-valuation prime support. #62 and #73 give explicit cautions against assuming parity isolation.

## 2. Arbitrary-band fixed-seed norm

Write G_r=1+X+...+X^(r-1), r odd>=5. Define R_{m,r}=Res(G_r,H_m) in Q. Then Q^(r-1) R_{m,r}=N_r/N_1 has the mod-8 class C N_1. Since r-1 is even, this is also the Q_2 squareclass of R_{m,r}. It is nonzero and nonsquare over Q whenever C N_1 !=1 mod 8, namely m=2,3 and all m>=4 outside the third quarter of their dyadic block. For m>=4 the three nontrivial classes are 3,7,5 in the first, second and fourth quarters respectively. This applies uniformly in r, not just r=m. The excluded third quarter only means that this particular dyadic test is inconclusive.

## 3. Periodic transfer and infinite families

Fix any such band m>=2, any even h>=2, odd b>=3, and any reduced positive rational a=u/v with m<a^h<m+1. Put r=b^h, L=lcm(1,...,m-1), J0=L*2v*phi(2v). For every odd prime p>m+1 with p coprime to 2v and p not dividing the numerator of H_m(1) or R_{m,r}, and with (R_{m,r}/p)=-1, every sufficiently large positive multiple j of J0 gives the nonsquare discriminant of
s=b+u(p^j-1)/v, n=s^h.

Indeed p^j-1 is divisible by 2v(p^L-1): split the geometric quotient (p^j-1)/(p^L-1) into blocks of length phi(2v); there are a multiple of 2v blocks, identical modulo 2v by Euler's theorem. Thus s is an odd integer, s=b mod (p^L-1), n=r mod (p^L-1), and n/p^(hj) tends to a^h in (m,m+1). Consequently the leading band at p is exactly m, with maximal power P=p^(hj). The coefficient identity P F_n = H_m(X^P) mod p holds in Z_(p)[X]. Since G_n is monic,
P^(n-1) disc(F_n) = n Res(G_n,P F_n) (n=1 mod 4).
After reduction, Res(G_n,H_m(X^P)) equals Res(G_n,H_m)^P = Res(G_n,H_m) in F_p (Frobenius, also for inseparable G_n).

All nonzero roots alpha of H_m in characteristic p lie in F_(p^L), since H_m/X has degree m-1 and each irreducible factor degree divides L. No alpha=1 occurs by the excluded H_m(1) primes. For alpha!=0,1 the geometric sum G_n(alpha)=(alpha^n-1)/(alpha-1) agrees with G_r(alpha); at zero both are 1. The leading coefficient factor in Res(H_m,G_n) agrees with Res(H_m,G_r) because p-1 divides n-r, and the sign on reversing the two resultants is 1 since n,r odd. This establishes Res(G_n,H_m)=R_{m,r} mod p, with multiplicity, without any separability hypothesis on H_m. Thus the resultant is a nonsquare p-adic unit. Since n=s^h and P^(n-1) are rational squares, the discriminant is nonsquare even if p divides n.

Since R_{m,r} is rational nonsquare, its quadratic character has value -1 on exactly half the primes in the relative natural density sense (PNT in fixed arithmetic progressions); removing finitely many bad primes does not change density. If two bands have different nontrivial mod-8 classes, their norm squareclasses are independent, even with different odd seeds and even powers, because each and their product are dyadically nonsquare. The two characters yield relative prime density 3/4 for at least one negative witness and 1/4 for each of the four sign patterns. This generalizes the band-two/three construction, though the exponent stride here is deliberately coarse.

For each of the certifying primes, the resulting degrees visit the hard third dyadic quarter infinitely often: log_2 n = hj log_2 p + log_2(a^h)+o(1), and log_2 p is irrational for odd prime p. The same holds restricted to j multiples of J0. Thus these are not merely reproductions of degrees already handled by the direct dyadic discriminant test.

## 4. Verification and residual obligation

Local exact Python/SymPy replay of the associated checker passed 1840 full mod-8 determinants, 1820 primitive cyclotomic multiplication determinants, 96 exact rational norm comparisons, 67 full normalized local resultant comparisons, 182 large-exponent slope-period controls. Python code uses exact integers/rationals, unit-pivot elimination mod 8, independently constructed cyclotomic polynomials, and finite-field Euclidean resultants. The slope checks use h=2; extension to even h is mathematical (not an experimentally verified general theorem). The computation verifies the finite instances only. Lean 4.36, Lake, Elan are absent and Git DNS fails in this environment; repository tests, cache and verifier were not run. No formal or linked promotion. The Lean file is an unverified candidate for the geometric sum transfer sublemma.

First formal goal: for a monic cyclic quotient over ZMod 8, compute the traces of the two dyadic coefficient layers and use the determinant expansion. Then prove the Mobius inversion and finite-field resultant transfer, and finally attach the literature's discriminant/Galois bridge. Suggested commands:
    python3 Yamamura/Research/check_arbitrary_band_dyadic.py
    lake exe cache get
    lake env lean Yamamura/Research/ArbitraryBandDyadicTransfer.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining decisive pointwise obligation: for arbitrary fixed odd square n in the hard dyadic quarter, prove existence of an admissible p and band whose local squareclass is negative, or establish a global parity argument. The new theorem constructs families with p fixed first and n varying; it does not reverse those quantifiers. The primitive mod-8 classification identifies cancellation instead of assuming it cannot occur.

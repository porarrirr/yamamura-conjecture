# Third-band recurrence and independent paired squareclasses

Refs #1 (target, exploration), #2, #27, #29, #49. Mathematical research candidate, not a change to the active route.

Let G_n=1+X+...+X^(n-1), B_n=(2^n+1)/3 for odd n, Q=2X²+3X+6, and R_n=Res(G_n,Q). Define u_0=2, u_1=-3, u_{j+2}=-3u_{j+1}-12u_j.

## 1. Exact recurrence and independent characters
For the two complex roots alpha,beta of Q, alpha+beta=-3/2, alpha beta=3 and (alpha-1)(beta-1)=11/2. The numbers 2alpha,2beta have sum -3 and product 12, so u_n=(2alpha)^n+(2beta)^n. Since G_n is monic and 2(n-1) is even, resultant symmetry gives
```
R_n = 2^(n-1) G_n(alpha)G_n(beta)
    = (2^n + 6^n - u_n)/11.
```
R_n is a positive integer: the roots are conjugate non-real and have absolute value sqrt(3)>1. For n>=2, u_n=1 mod 8, by the two consecutive base cases u_2=-15,u_3=81 and recurrence. Thus R_n=5 mod 8 for n>=3. For odd n>=3, B_n=3 mod 8, and B_n R_n=7 mod 8. All three are positive odd nonsquares. Consequently their two rational squareclasses are independent. Neither their span nor its nontrivial members equal the class of -1, 2 or -2: the integers are positive odd, and nontrivial products are 3,5,7 mod 8. 

## 2. Connection to actual discriminants
Let p>3 be prime, n odd, and q=p^j be the largest p-power <=n. For m=floor(n/q) equal to 2 or 3, reduction of qF_n modulo p is H_m(X^q), where H_m=sum_{i=1}^m X^i/i. Every term except those indexed by iq vanishes: v_p(k)<j for the other k. In the resultant, raising roots of G_n to q permutes the multiset of roots in characteristic p (including multiplicities, since coefficients are in F_p and Frobenius is an automorphism of the algebraic closure). Also Res(G_n,X)=1 for odd n. Thus
```
Res(G_n,q F_n) = B_n / 2^(n-1) mod p  (m=2)
Res(G_n,q F_n) = R_n / 6^(n-1) mod p  (m=3).
```
By the discriminant identity in the 2025 paper, disc(F_n)=(-1)^(n(n-1)/2) n q^(-(n-1)) Res(G_n,qF_n). In particular for odd square n>1 the rational factor n q^(-(n-1)) is a square and the sign is positive. A negative Legendre symbol of B_n or R_n in its corresponding band certifies nonsquareness. Zero character is not classified. The identity is valid even if p|n, but we use p not dividing the shifted roots below.

## 3. Paired shifted-square towers
Fix any odd d>=3. For prime p>3, p!=11 and exponent e a positive multiple of 8, set t=p^e and
```
s_2=d+3(t-1)/2; n_2=s_2^2,
s_3=d+7(t-1)/4; n_3=s_3^2.
```
Assume t>8d (automatic for all large p uniformly in e>=8) and p does not divide (2d-3)(4d-7). Both roots are odd integers: t=1 mod 8. Moreover 2t²<n_2<3t² and 3t²<n_3<4t², from 3/2<s_2/t<13/8 and 7/4<s_3/t<15/8. Since p>=5, t² is the largest p-power <= either n_i. Since (t-1)/(p²-1)=sum_{j=0}^{e/2-1}p^(2j)=0 mod 4, both roots are congruent to d mod p²-1. Thus n_i=d² mod p²-1. For p!=2,3,11, both roots alpha,beta of Q mod p lie in F_(p²)^* and neither equals 1, including the repeated-root case p=13. Consequently G_n(alpha),G_n(beta) and 2^(n-1) are periodic mod p with period p²-1. Similarly B_n is periodic (p!=3). Hence
```
B_(n_2)=B_(d²) mod p,
R_(n_3)=R_(d²) mod p.
```
The two Legendre symbols of the fixed seed constants give independent certificates for the two towers, for every such exponent. For d=3, B_9=171=3²*19 and R_9=906061=13*69697. The prime p=17, for example, has (+1,-1), so the third-band certificate succeeds when this paired second-band test does not. The same occurs at p=31,61,67,73.

By Dirichlet's theorem/PNT in arithmetic progressions and quadratic reciprocity, for fixed d the four pairs of signs each have relative natural prime density 1/4. Proof: in a common modulus (e.g. 8B_(d²)R_(d²)), the two quadratic characters are independent; a proper subgroup image in {+1,-1}² would give a nontrivial product equal to the principal character, contradicted by the independent squareclasses. Adding the two characters of -1 and 2 proves the same sign distribution in each odd residue class mod 8. A finite number of excluded primes does not change density. Therefore 3/4 of primes (also in every fixed odd mod-8 class) certify at least one full tower, and 1/4 certify the third but not the second. No claim that the other local primes fail for n_2.

## 4. Arbitrarily many independent pairs
Inductively choose distinct odd prime seeds d_i>=3 so that d_i>p² for every prime p dividing an earlier B_(d_h²)R_(d_h²). This finite condition is possible. For any such p, p is odd; 3 divides B_(d²) only if d=3 (LTE or G_n(-2) mod 3), and R_n is a unit mod 3 because Q=2X². For any other odd p, view the roots of Q in F_(p²). If a root is 0 then G_n(0)=1; if it is 1 then G_(d_i²)(1)=d_i² is a unit mod p; otherwise vanishing of G_(d_i²) would require an element of order d_i or d_i², impossible since d_i>p². The leading coefficient 2 is a unit. For B, use G_(d_i²)(-2), with the identical argument even for p=3. Therefore the products are pairwise coprime across seed blocks. Within each block the two squareclasses are independent by Section 1, so unique factorization proves independence of all 2K classes. The same argument with -1 and 2 preserves independence. For every fixed K, the proportion of primes failing all 2K tests is exactly 4^(-K), in each odd mod-8 class as well. Taking increasing finite K shows density one of primes admitting at least one seed/slope with a certified full tower. This is a density of primes admitting families, NOT a density or pointwise claim about all degrees. In particular the seed may vary with p; it need not certify a prescribed degree.

Explicit pairwise coprime blocks from the replay: d=3,5,7,13,17,19. The proof does not require factoring the constants for arbitrary seed selection, only existence of a finite support.

## 5. Scope and verification
Exact independent Python 3.13.5/SymPy replay: 99 integer resultants and paired mod-8 checks, 552 full degree finite-field resultants (bands 2 and 3), 15 pairwise coprimality checks, 5874 tower residue transfers for primes <1000, six seeds and e=8,16,24. d=3 sign counts (--,-+,+-,++)=(52,31,35,45) after excluding zero and p=11,2,3. Runtime 11.16 s, peak RSS 129996 KiB. Command: python3 Yamamura/Research/check_third_band_recurrence.py.
Lean/lake/elan absent; git clone/ls-remote DNS failed. Lean candidate, repository tests and verifier NOT RUN. `ThirdBandRecurrence.state_mod8`, `u_mod8`, and the resulting mod-8 numerator residue are kernel-checked. First remaining formal obligation: identify the recurrence with the integral resultant, and prove monic resultant reduction and finite-field periodicity. Analytic AP density is a separate dependency, not formalized. Next: lake exe cache get; lake env lean Yamamura/Research/ThirdBandRecurrence.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.
Remaining obstruction: for a prescribed odd square n, find an admissible p in an appropriate p-power band with negative character, or use a different global argument. The independent auxiliary squareclasses alone do not control the locations of their nonresidue primes. No complete proof/refutation or proof graph/target/route edit.

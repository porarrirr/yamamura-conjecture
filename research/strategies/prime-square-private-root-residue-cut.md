# Prime-square private square-root residues and a finite-local cancellation barrier

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544910266), #235/#251/#253/#255/#256/#276/#283/#284/#301/#304/#305/#307/#308/#309. Primary role: mathematical research. Prose proof candidate, not a complete solution. Credit #305/#307 for the lift exclusion and lower norm normalization, #301 for the common-kernel mass estimate, #255 for the earlier split-prime model. The new delta is a pointwise exact integer root residue and strengthened size/divisor cut for the nonlifting part, including after stripping all small primes, and a finite-local cancellation model preserving arbitrary prescribed small-prime valuation and unit precision, with a quantitative height bound via Linnik.

## 1. Setup

For odd prime q, n=q^2, L=lcm(1,...,n), u=L/n, A=L F_n, let R=Res(Phi_q,A), S=Res(Phi_(q^2),A). The two actual norms are positive odd q-units and [disc(F_n)]=[RS] (the scalar n L^(1-n) is a square). Write R=D W^2 for its canonical squarefree kernel D and square part W. No auxiliary cyclotomic value is substituted.

For any prime p dividing R, p is different from 2,q and f=ord_q(p) divides v_p(R), by the unramified cyclotomic ideal norm formula. By #305/#307 (also the q-square specialization of #253), every prime dividing S satisfies p^f=1 mod q^2. The proof of that filter uses the degree of H_m for p<=n, and interpolation of the q residue-class rows for p>n; see #305, section 2. Define a lifting prime by p^f=1 mod q^2, equivalently p^(q-1)=1 mod q^2. For each lifting prime in R, p^v_p(R)=1 mod q^2. For every prime in R, p^v_p(R)=1 mod q. Likewise every prime-power contribution to S is 1 mod q^2.

The normalization from #305/#307 is R=u^(q-1) mod q^2. Indeed q^2 F_n evaluated at a primitive q-th root equals 1+q H_(q-1) mod q^2, hence 1 mod q^2; take the product over conjugates and restore u. #307 additionally gives R=u^(q-1)(1-q^2) mod q^3 for q>=5 and S=u^(q(q-1)) mod q^3. We use the lower normalization modulo q^2, not an unproved stronger nonvanishing assertion.

## 2. Exact private square-root theorem (unconditional implication for every q)

Let N be the full nonlifting part of R, i.e. the product of p^v_p(R) over nonlifting primes p. This is distinct from the squarefree kernel. Since all the omitted lifting prime-power contributions are 1 mod q^2,
    
    N = R = u^(q-1) mod q^2.

If RS is a square, N=T^2 for a positive odd integer T dividing W: no nonlifting prime divides S. Let a be u^((q-1)/2) mod n, chosen in [1,n-1], and r be the unique odd integer in {a,n-a}. Then necessarily

    T mod (2n) is r or 2n-r,
    T >= r, and r=1 or r>=2q-1.                         (1)

Proof: T^2=a^2 mod q^2. Since q does not divide a or T, q cannot divide both T-a and T+a. Therefore q^2 divides one of them, so T=+/-a mod q^2. Oddness gives precisely the stated two classes modulo 2n. Also a^2=1 mod q, hence r=+/-1 mod q. The only positive odd integer less than 2q-1 in these two classes is 1. If r=1 but N>1 then T>=2n-1. Finally T|W by the valuation formula for canonical W.

Thus if W has no divisor in the two exact residue classes, RS is nonsquare. In particular W<r suffices. If the Fermat quotient of u is nonzero then r!=1, so W>=2q-1 is necessary under squareness, improving the bound W^2>=2q+1 of #307 without an odd residue-degree assumption. The exact r can be much larger: q=41 gives r=1639; q=59 gives r=3421. Both q^2 are in the third dyadic quarter. This is a conditional size criterion, not a claim their actual W is that small. When the Fermat quotient of u vanishes, (1) still forces T>=2n-1 if N is nontrivial. These bounds concern actual private repeated prime powers, not just a character sum.

## 3. Large-private-part cut and combined mass bound

Let A0=product_(p<=n) p^v_p(R), and let N0 be its nonlifting part. If any exponent in N0 is odd, we already have a private witness. Otherwise N0=T0^2, an exactly known integer after computing the small-prime valuations. Let Ninf=N/N0. The congruence of section 2 implies

    Ninf = (a/T0)^2 mod n.

Here division is modular, since T0 is coprime to q. Define rinf as the odd representative in {b,n-b}, where b=a/T0 mod n in [1,n-1]. If RS is square then Ninf=Tinf^2, Tinf|W, and Tinf mod 2n lies in {rinf,2n-rinf}. Every prime dividing Tinf exceeds n. Consequently, if rinf!=1, or if Ninf>1 is independently known, then

    Tinf >= 2n-rinf.                                  (2)

Indeed Tinf>1 implies Tinf>n, and the smallest member of the two residue classes above n is 2n-rinf. If rinf!=1, Tinf=1 is excluded. Moreover, whenever 1<Tinf<(n+1)^2, Tinf must be prime (all its factors exceed n); in this case its order modulo q divides 2 because v_p(R)=2 for that nonlifting prime. Thus an upper bound in that range reduces the remaining private repeated part to checking explicitly known prime candidates in two residue classes. In general any independent bound W<2n-rinf with rinf!=1 is a pointwise nonsquareness certificate. Neither W nor the size of Ninf is presumed bounded this way universally.

Under the square hypothesis set D0=product_(p<=n, v_p(R) odd) p and Dinf=D/D0. Every prime dividing Dinf is a lifting prime and is disjoint from Ninf. In particular

    Dinf Tinf^2 | R/A0.

If additionally D>1, apply the Band-1 GRH estimate of #301 (RH and Dirichlet GRH for the actual kernel character), log D >= c1 q - O(1), c1=0.292162488880... . Combining with (2), when rinf!=1 or Ninf>1, yields the strengthened joint necessary bound

    log(R/A0) >= c1 q - O(1) - log D0 + 2 log(2n-rinf).

The independent unconditional factor Dinf Tinf^2 divisibility does not use GRH. The analytic bound is conditional on #301's estimate and D>1; it does not cover D=1 and does not close the 5.346-fold constant gap of #283. Even the full lower norm has a coarse upper bound (q-1) log(L(1+H_n)), of order q^3, so this inequality alone is not a contradiction.

## 4. Why finite local constraints plus the coarse height need not close the problem

The following strengthens the earlier abstract split-prime model #255. It does NOT construct actual harmonic resultants or a counterexample to Yamamura.

Fix q and any finite local data at all p<=n: take the exact small-prime valuations of R,S and their stripped unit residues modulo p^k_p, k_p>=1 (at q take k_q>=3, at 2 take k_2>=3). Suppose that R/S is a square in Q_p at every such p. This is a conditional premise: if false there is already a witness. Write B0=product_(p<=n) p^v_p(S). Then A0/B0 is a rational square by the matching valuation parities. Put U=R/A0, V=S/B0; these are units at every p<=n, and U/V is locally square there. Also U=1 mod q, V=1 mod q^2 from the residue-degree and lift facts in section 1.

For any fixed c>0, construct distinct primes P,X,Y>n satisfying P>=exp(c q) and integers

    R*=A0 P X^2,    S*=B0 P Y^2.

They have the same prescribed valuations and stripped unit residues as R,S at every p<=n, respectively. Their product is a square, both are nonsquares (the fresh common prime P has valuation 1), all newly introduced primes satisfy the respective norm residue-degree and upper lift conditions, and common odd support above n has log mass at least c q. In particular the q^3 norm congruences, all the finite local square tests, the lower-only Fermat quotient constraints and the forced-private-repeat cuts are compatible with these abstract integers.

Construction: at p!=q prescribe P=U mod p^k_p, X=1 mod p^k_p and Y a square root of V/U modulo p^k_p. Such a unit root exists by the local square premise, including p=2. At q prescribe P=1 mod q^k_q, X the root of U congruent to 1 mod q, and Y the root of V congruent to 1 mod q^2. Hensel lifting gives both roots; the latter starts at modulus q^2 with root 1 and derivative 2 a unit. This makes P,Y fully split modulo q^2 and X split modulo q, so every new prime-power contribution has the allowed residue degree. If U!=1 mod q^2 then X is necessarily nonlifting and contributes exactly an even valuation 2 to R*. All prescribed prime residues are units. CRT and Dirichlet give the three distinct primes, chosen as large as needed. The small support restrictions of #301/#307/#308 continue to hold since small valuations have not changed. The large common prime is fully split, precisely the case not excluded by those arithmetic filters. This construction does not satisfy or test the actual harmonic common-root equations at the three new primes.

Quantitative version: let M=product_(p<=n) p^k_p and choose an auxiliary prime ell>max(n+4,exp(c q)+4), at most twice this maximum plus a fixed additive constant (Bertrand). Impose P,X,Y congruent to ell-1,ell-2,ell-3 modulo ell, respectively. These are distinct unit residues, force all three primes >n and P>=exp(c q). Apply Linnik's theorem (absolute C,L with the least prime in any reduced class modulo m at most C m^L; see e.g. https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/blms.12990) to each class modulo M ell. Thus
    
    log(R*/A0), log(S*/B0) = O(log M + log ell)
                          = O(sum_(p<=n) k_p log p + q + log n)

for fixed c. For bounded local precision this is O(q^2) by Chebyshev's theta bound. This quantitative refinement shows compatibility with the coarse O(q^3), O(q^4) norm heights whenever the small-prime parts leave an adequate O(q^2) margin below the respective height bounds. No universal claim about that margin for actual norms is made. If it fails, the exact height may be informative. The construction cannot be used to conclude that actual large prime collisions exist: it deliberately omits the harmonic equations at those primes and sharp height/radical information.

## 5. Remaining mathematical obligation and verification

To finish the prime-square branch, a new pointwise fact about actual harmonic norm values is required. Examples of sufficient missing facts: an odd private valuation for every exceptional q, an independent sharp bound on W below r or below the stripped threshold (2), or an incompatible upper bound on the common kernel above n (together with D>1). The all-small-prime-local-square premise in section 4 is not asserted for any actual q beyond known tests. The abstract model does not refute the conjecture and is not a claim of actual local-square data for an exceptional degree. No density or finite-range improvement is claimed. #304/#308's families/density and #309's formal ramified cutoff do not discharge these obligations.

Exact hosted V8 BigInt replay PASS: 22 actual lower norm congruences (q<=83) via multiplication determinant in the monic Phi_q quotient, five full integer determinants (q<=13), 48,462 exhaustive odd residue cells, one nonzero small valuation, four stripped congruence controls, and one synthetic model using trial-division-certified distinct primes P=3572003, X=2847601, Y=229027 at q=7 with prescribed q^3 normalization and local units modulo 8,9,25. The synthetic small data are not actual q=7 norm valuations. No kernel verification of the mathematical claims. The checker is emitted from the executed V8 function. Node CLI/fresh checkout NOT RUN. Local git ls-remote failed DNS; Lean/lake/elan absent, so cache, project tests and verifier NOT RUN. Draft under AGENTS.md. First formal goal: verify the elementary residue lower-bound module, then prove the prime-square root dichotomy, norm valuation congruences and strip identity. First unresolved mathematical goal: prove a universal sharp bound or private-valuation witness using the actual harmonic equations. No Target/Result/graph/route/STATUS/verifier changes.

Replay:
    node Yamamura/Research/check_prime_square_private_root.js
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquarePrivateRoot.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## 6. Concurrent review through #323

#310/#312 optimize the positive-definite Band-2 spectral constant to about 0.1297566, leaving approximately a 5.342-fold conductor gap; this agrees with the obstruction to solving the case merely by changing that weight. #312 also strengthens the small-band collision cut (Bands 1–6) and independently proves the nonlifting gcd separation. Credit that overlap; section 2's new statement is the exact square-root residue and the resulting size/divisor bounds, not gcd separation. #311/#322 provide higher-depth relative norm congruences, and #318 provides a complementary upper-norm orbit-weighted square-root height cut. The present lower nonlifting-part root cut and small-prime stripping differ from those reduced-ratio and upper-excess bounds. In section 4, take k_q>=7 (or any prescribed greater finite precision) to preserve the actual q-adic residues needed by #311/#318/#322; the fully split construction remains possible. The model thus explains why fixed-depth congruences alone do not settle actual large-prime cancellation. No claim to satisfy the exact global height cut unless the margin condition holds. #313 and #323 concern ramified/coprime inflation and do not establish arbitrary prime-square witnesses. Other #314–#321 address non-square analytics or mixed conductors. No complete pointwise proof identified in the concurrent summaries.

## Lean root dichotomy input

`Yamamura.Research.PrimeSquarePrivateRoot` compiled and kernel-replayed clean (elementary residue bounds). Additionally `Yamamura.Research.PrimeSquareRootDichotomyInput` kernel-checks the prime-square root dichotomy inputs: `x² = y² ↔ x = ±y` over fields and in `ZMod p` for prime `p`, the difference-of-squares factorization, power halving `u^(2k) = (u^k)²`, and integral-domain zero-product cancellation. The norm/strip congruences and the actual harmonic-equation bridge remain unformalized.

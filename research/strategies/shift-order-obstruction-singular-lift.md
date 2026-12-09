# Shifted-order prime-power obstruction and exact singular first lift

Refs #1 (target, exploration), #5/#142, #151/#174/#202/#207/#212/#213/#215/#218/#225/#227/#228/#229. Primary role: mathematical research. Base main 00c744462ecc6345bdaab4d24841d3acf07b9029. Scope comments 7541980843 and 7542074344. No final proof, no graph or route edit. The arguments below are mathematical proofs at candidate status pending independent review and Lean formalization.

## 1. Exact normalization and the open obligation

Let F_n=1+sum_{k=1}^n X^k/k, G_n=(X^n-1)/(X-1), n=s^2>1 with s odd. For every prime p set q=p^e, e=floor(log_p n) (q=1 if p>n), A=q F_n in Z_(p)[X]. By the discriminant identity and n=1 mod 4,
    disc(F_n) = (s/q^((n-1)/2))^2 Res(G_n,A).
Thus the exact resultant local square class, including zero mod p, suffices. The rational resultant is nonzero: F_n has no zero on the closed unit disk by Enestrom--Kakeya (or #151's proof), and G_n has only unit-circle roots. The discriminant is positive by conjugate pairing. With L=lcm(1,...,n), R=Res(G_n,L F_n) is a positive integer in the same rational square class. Therefore the target for these n is equivalent to existence of a prime with odd v_p(R). This last equivalence is NOT an independent proof of existence. In particular, if all primes <=n are local squares, a counter to global squareness must occur at a prime >n (and such a prime must have odd valuation somewhere if R is nonsquare).

For p<=n and m=floor(n/q)<p, the reduction is Abar=X^q H_m(X)^q with H_m(X)=sum_{j=1}^m X^(j-1)/j in F_p[X]. #151 supplies the second-band class 3(2^n+1) for odd squares in the nonsingular case, #174 the third-band norm, and #202 the arbitrary-band determinant compression. Those formulas do not select p. #207/#212/#215/#225 construct primitive factors with negative auxiliary character but admissibility and sometimes singularity remain separate. #213/#222 are finite scans, and #228 is an exceptional-set bound candidate, not a pointwise result. #227's dyadic table is 1 for normalized discriminants of squares in the third quarter; refining a known unit 1 mod 8 cannot change its Q_2 square class.

## 2. A general obstruction for shifted orders of large relative size

The following is an all-prime-power obstruction, rather than a fixed-prime or near-band-edge obstruction. No primality conjecture or logarithmic independence is used.

**Theorem (bounded quotient exclusion).** Let P_1,...,P_J be any finite collection of nonconstant integer polynomials, and let D,K be fixed positive integers. For every fixed finite set S of rational primes, there are infinitely many odd squares n=s^2>1 in the strict hard dyadic quarter, with disc(F_n) a nonzero local square at S union {2}, such that NO prime power Q satisfies
    r | P_i(n),  1 <= P_i(n)/r <= D,
    r | Q-1,     1 <= (Q-1)/r <= K
for any positive integer r and index i. This holds even if s is additionally restricted to any prescribed arithmetic progression admitting odd integers. The square-class assertion uses the dyadic identity of #227/#5; the order exclusion itself is independent of discriminants.

Proof.

(1) Elementary Schur lemma with excluded primes: a nonconstant f in Z[T] has a prime divisor of a nonzero value outside any finite set E. Indeed pick t0 with A=f(t0) nonzero and let M be the product of primes of E. For integer u, f(t0+A M u)/A is an integer congruent to 1 mod M (expand the polynomial difference). Its absolute value is unbounded as u grows, so choose u for which the absolute value exceeds 1; a prime factor of that quotient is outside E and divides the original value.

(2) For each of the finitely many triples (i,d,k), 1<=d<=D, 1<=k<=K, apply (1) twice to f(T)=d+k P_i(T^2), obtaining two distinct primes ell_1,ell_2 dividing respective values f(t_1),f(t_2). Exclude all primes dividing d or the prescribed progression modulus, 2, and all earlier chosen primes. Then enforce s=t_j mod ell_j for each j. By CRT together with oddness and the prescribed progression, all requirements give one nonempty progression s=a mod M. For every s in this progression, if Q=1+k P_i(s^2)/d is a positive integer, both ell_1 and ell_2 divide Q, since d is invertible at them. Thus Q is not a prime power. The proposed r would give exactly this Q, a contradiction. Notice that we do not need to factor P_i(n) or any cyclotomic value, and every auxiliary prime can be chosen independently.

(3) To impose the hard quarter and first leading bands at the finite prescribed set S, enlarge S by 2 and use simultaneous recurrence as in #5, with the new arithmetic progression retained. Fix small delta>0 such that (8/5)exp(+-2delta) lies strictly in (3/2,7/4). Partition the unit cube of fractional parts of k/log p, p in S union {2}, into finitely many boxes of side at most delta/max(log p). Infinitely many integers k lie in one box; subtract a fixed k0 in that box. For arbitrarily large T=k-k0 there are positive integers e_p with |T-e_p log p|<=delta. Choose s=a mod M nearest exp((T+log(8/5))/2); the absolute error is at most M/2, so log(s^2)=T+log(8/5)+o(1). Hence all ratios n/p^e_p lie strictly in (3/2,7/4). For odd p this is the first leading band; Abar=X^q and Res(G_n,A)=1 mod p, including p|n, so the normalized resultant is a local square by Hensel. At 2 the strict third quarter gives a unit 1 mod 8 by #227/#5. These are nonzero squares, and n tends to infinity. QED.

**Scale corollary.** For a polynomial P of degree h>=1 with positive leading coefficient, and any fixed B,C>0, take D >= B sum |coeff(P)|, K>=BC, rounding up. For n>=1, if r divides P(n), r>=n^h/B and Q<=C n^h with r|Q-1, the two quotients lie in these fixed ranges (P(n)>0 for large n). Therefore infinitely many hard-quarter squares exclude ALL such orders at ALL prime powers Q in that range, simultaneously for finitely many P,h,B,C. In particular, for any fixed shifts c, slopes a>0, and any fixed B,C, the orders r|a n+c with r>=n/B cannot occur in any F_Q^* with Q<=Cn on these degrees. The conclusion is independent of the base (2, -2, 3, or arbitrary nonzero element). It applies to leading-band witnesses at p<=n, and also to roots in F_(p^f) whenever p^f<=Cn, e.g. f<=e for a band p^e<=n. It does not exclude f>e in general, or small orders. By taking B,C and the finite shift list to grow along a diagonal sequence, one obtains degrees on which bounded relative-order constructions all fail, without a uniform rate in n.

This obstruction differs from #142: p^e need not be close to any band edge. It also differs from the isolated failure controls in #207/#212/#225: one progression kills every candidate Q with the two bounded quotients, for all sufficiently large degrees in it that satisfy the local constraints. It does NOT disprove primitive negative-character existence as an abstract cyclotomic prime factor; those factors can be outside the usable scale. #204's r<=s+2 small-order route remains possible and is not excluded.

## 3. First-lift resultant formula, including inseparable reductions

Let p be any prime, G monic of degree N over Z_(p), A any polynomial, and let bars denote reduction mod p. Put H=gcd(Gbar,Abar) monic, d=deg H, U=Gbar/H, V=Abar/H. Lift H,U to arbitrary monic polynomials h,u of the same degree and V to any v. Define
    G1=(G-hu)/p, A1=(A-hv)/p,
    B=U A1bar - V G1bar.
Then
    p^d | Res(G,A),
    p^(-d) Res(G,A) =
       (-1)^(d(N-d)) Res(U,V) Res(H,B)  (mod p).
In particular v_p(Res(G,A))=d iff gcd(H,B)=1; otherwise the valuation is >=d+1 (or the resultant is zero). The expression on the right determines the normalized unit when nonzero. No separability, coprimality of H and U, or restriction on A's degree is required. If d=0 or N-d=0, empty determinants are 1.

Proof. Regard the resultant as determinant of multiplication by A in Z_(p)[X]/G. In the domain use the basis
    1,...,X^(N-d-1), u,Xu,...,X^(d-1)u.
In the codomain use
    h,Xh,...,X^(N-d-1)h, 1,...,X^(d-1).
Both are integral bases: monicity gives triangular change matrices when the low-degree vectors are placed first. The domain has determinant 1; the codomain basis determinant is (-1)^(d(N-d)). Mod p the first block of the map is multiplication by V in F_p[X]/U, since Abar=HV and Gbar=HU. The bottom-left block vanishes. All last d columns are divisible by p, since A u = vG+p(A1 u-v G1); this identity also identifies the bottom-right block after dividing those columns by p as multiplication by B in F_p[X]/H. The determinant of the divided-column matrix is block upper triangular modulo p. Multiplying its two diagonal determinants and accounting for the codomain orientation gives the formula. Since gcd(U,V)=1, the first factor is nonzero. This proves the iff, including repeated factors.

For deeper singularity, in these bases write the original matrix as blocks P,Q,R,S with P invertible over Z_(p), Q,R,S zero mod p. Then
    det(M) = det(P) p^d det(M1), M1=(S-R P^(-1) Q)/p.
Here P has size N-d, and M1 has size d. Repeat with arbitrary rank-revealing row/column bases over F_p and integral lifts, recording basis determinants for the unit class. Each step adds the current nullity to the valuation and multiplies by the pivot unit and basis sign. A nonzero determinant guarantees termination because every nonterminal step removes at least one unit of valuation. This is an exact general local parity algorithm, not a claim that a chosen prime will have odd parity. It avoids assuming a singular prime is a witness merely because a critical root exists (#181). It works even when p|n.

**Unramified leading-band specialization.** Suppose p<=n, p does not divide n, q=p^e, and m=floor(n/q). The polynomial Gbar is squarefree, hence H=gcd(Gbar,H_m) has degree d<=m-1. Every root of H has multiplicity at least q in Abar, so H divides V, and gcd(H,U)=1. Consequently B mod H equals U times A1bar, and A1bar mod H equals the reduction of (A rem h)/p (monic remainder). This yields the exact criterion
    v_p(Res(G_n,A))=d iff gcd(H, ((A rem h)/p)bar)=1.
For square n, if d is odd and this gcd is 1, p is an actual discriminant witness. If d is even, the full unit formula can still yield a witness. H is computable using X^n mod H_m (remove the root 1 because p does not divide n). The remainder of A can be evaluated modulo p^2 in a quotient of dimension d<=m-1. This does not require factoring H into roots or excluding nonlinear/repeated H_m factors. In the ramified case use the full formula, since H may have repeated factors and the simplification need not apply.

For the second band p>=5 with p not dividing n, a singular output means (-2)^n=1 mod p; H=X+2, d=1. The criterion is simply q F_n(-2) !=0 mod p^2 (it is already zero mod p). Thus a first-layer singular prime gives odd valuation rather than a zero that is discarded. This is compatible with, not a replacement for, #151's nonsingular criterion. Similarly the third band has d<=2; the same first lift works for either splitting type. At larger m the formula applies without any new orbit classification. The unresolved pointwise obligation is to prove for every hard-quarter n either a nonsingular negative unit (as in #151/#174/#202), or a prime satisfying this or a deeper odd-valuation/non-square-unit criterion. The formulas themselves do not establish that disjunction.

## 4. Reproduction and limitations

Python 3.13.5, SymPy 1.14.0; exact integer/rational/modular arithmetic.
    python3 Yamamura/Research/check_shift_order_obstruction.py
    python3 Yamamura/Research/check_singular_resultant_lift.py

Local replay of identical intended script bytes:
- 35 and 171 rational forms for two CRT constructions; 23 and 83 integral values, all divisible by the assigned two distinct primes. Modulus bits 554 and 3607; degree bits 1115 and 7224. Fixed first bands at [3,5,7] and [3,5,7,11], respectively, exact strict hard-quarter tests. 1.59 s, 95760 KiB.
- 500 seeded integer polynomial pairs, including 281 repeated gcds; 403 first-lift units, 97 deeper zeros; exact independent multiplication-matrix determinants agree with the formula. Two hard-quarter unramified odd-valuation controls: n=25,p=11,m=2,H=X+2, correction 5 mod 11; n=441,p=43,m=10,H=X-13, correction -9 mod 43 (the latter agrees with #96's valuation). Independent direct degree-25 integer matrix gives Res mod 121=66, unit 6. 9.27 s, 133700 KiB. No new finite coverage claim. The initial comparison used SymPy's polynomial resultant directly and produced a sign mismatch; changing to the specified monic multiplication determinant resolved the mismatch. The independent determinant and basis proof fix the convention; the final controls use only this determinant.

Script blob hashes from local git hash-object: check_shift_order_obstruction.py c69bab4bf2c3336addd863a8288e2ad2b011ed85; check_singular_resultant_lift.py e5cc23b4146fbabc2e74de8431d55bda500881e9.
Lean/lake/elan unavailable; git ls-remote failed with Could not resolve host: github.com. Fresh checkout, lake cache, repository tests, Lean and scripts/verify.py NOT RUN. No formal/linked assertion. First formal goal: prove the determinant identity for a matrix with its last d columns divisible by p, then the two monic quotient bases and B formula; independently formalize the elementary Schur lemma and CRT progression. Next commands from the branch checkout:
    lake exe cache get
    python3 Yamamura/Research/check_shift_order_obstruction.py
    python3 Yamamura/Research/check_singular_resultant_lift.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The universal adaptive prime-existence theorem is still open. Do not close #1 or promote the graph. No modifications to Target, Result, toolchain, verifier, graph or active route.

## 5. Concurrent PR comparison (latest metadata refresh after submission)

#233 appeared concurrently and contains a closely overlapping Schur/CRT obstruction for linear signed shifts and bounded indices, including positive lower relative density. The linear +1 case here is therefore not claimed as an independent novelty. The two-distinct-prime version above directly excludes the prime powers themselves, works for arbitrary finite polynomial lists and separate quotient bounds, and has the following immediate signed extension: for any finite set E of integers, replace each numerator d+kP_i(T^2) in step (2) by epsilon*d+kP_i(T^2), for all epsilon in E. Each is still nonconstant, so the same proof yields one progression on which every positive integral epsilon+kP_i(n)/d has two distinct prime divisors. Equivalently, exclude r|P_i(n), r|(Q-epsilon) with both positive quotients bounded. For E={-1,0,1}, this encompasses the signed order relations considered in #233, with general P_i and no surviving auxiliary primes. This extension is a prose argument, not an additional executed signed test or density claim.

#240 adds an independent oversized-order obstruction for r>n/4; #230 provides third-band ratio-order pools but not general admissibility. #237/#242/#243 study odd inertia rather than determinants; their first-layer valuations agree in spirit with section 3, but the determinant formula here applies to arbitrary monic G, arbitrary A and repeated reductions, without their cluster hypotheses. #239 and #244 give band-free complementary-resultant / evaluation Jacobi criteria, not universal existence; #246 bounds the frequency of singular primes and refutes automatic harmonic-value witnesses (n=49,p=1427 and n=25,p=2125327). The singular upper bound alone does not give a negative character, and our exact lift does not show an odd valuation occurs. These concurrent results confirm the remaining pointwise obligation rather than discharge it.

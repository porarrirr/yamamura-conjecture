# Prime-square actual cyclotomic rank: two sign involutions and a safe-prime cut

Refs #1 (target/exploration), scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544373678. Primary role: mathematical research. Candidate prose proof, not a complete solution. Read AGENTS, STATUS, graph, literature and failure index, and the relevant PRs including #55, #74, #75, #235, #251, #253, #255, #256, #269, #276, #283, #284, #288–#291. The main graph remains in exploration. Credit #55 for the witness pool and moving-window second-moment method; #253 for the high-multiplicity lift exclusion. The new delta is the balanced JOINT signs of the two actual prime-square norm factors, their full rank on weighted-density-one prime roots (including in the hard quarter), and the safe-prime small-support specialization. This is stronger factorwise information than #55, not a new density-one theorem for the total discriminant.

## 1. Normalization and exact factorwise bridge

Let q be an odd prime, n=q^2, L=lcm(1,...,n), A=L F_n, and R_j=Res(Phi_j,A) for j=q,q^2. Both R_j are positive odd nonzero integers (#151/#235). The derivative resultant identity gives disc(F_n)=n L^(1-n) R_q R_(q^2). The scalar is a rational square. Thus distinct squareclasses of the two ACTUAL norms suffice.

Let p>3 be prime, p!=q, P=p^e with e>=1 and 2P<=n<3P. Reduction of the exact integral polynomial gives
    A mod p = (L/P) (X+X^2/2)^P.
Here L/P is a p-adic unit. For d=q or q^2, deg Phi_d is even and the constant term is 1. Multiplicativity of resultants, product of roots =1, and Frobenius on F_p give the exact residue
    R_d = (L/P * 1/2)^phi(d) Phi_d(-2) mod p.
In particular, whenever the two residues are nonzero, their Legendre signs are
    a_q(p) = chi_p((1-(-2)^q)/3),
    b_q(p) = chi_p((1-(-2)^(q^2))/(1-(-2)^q)).
The scalar discarded in the character is a square. Their product is chi_p((1-(-2)^(q^2))/3). This uses the actual R_d and does not claim that prime divisors of auxiliary cyclotomic values divide R_d over Z. A negative sign at a unit R_d is a local nonsquare certificate for that integer, regardless of unknown valuations elsewhere.

## 2. Exact four-way sign balance (unconditional)

For each prime r=1 mod 4, choose a prime p_r=3 mod 4 dividing (2^r+1)/3. Such a prime exists because the positive integer is 3 mod 4; p_r>3 since v_3(2^r+1)=1 by LTE (r>=5). The element z=-2 in F_(p_r) has order exactly r: z^r=1, z!=1. In particular the p_r are distinct and log p_r<r log 2. This is #55's pool.

For t in F_r^*, define
    a(t)=chi_(p_r)((1-z^t)/3),
    c(t)=chi_(p_r)((1-z^(t^2))/3),
    b(t)=a(t)c(t).
Exponents are interpreted modulo r. All arguments are nonzero. The map t -> -t is a fixed-point-free involution, preserving c and reversing a, because
    (1-z^(-t))/(1-z^t)=-z^(-t)
has negative character (z has odd order and p_r=3 mod 4).
Since r=1 mod 4, choose u with u^2=-1 mod r. Multiplication by u reverses c by the identical inverse argument. Therefore c=+1 and c=-1 each occur on exactly (r-1)/2 classes, and within each half the involution t -> -t splits a equally. Each of the four ordered pairs (a,b) in {+1,-1}^2 occurs on EXACTLY (r-1)/4 of the nonzero t classes.

For a prime root q distinct from r and p_r and in the second band of p_r, section 1 identifies these signs with the actual norms. The two mixed patterns (-1,+1) and (+1,-1) separately certify disc(F_(q^2)) nonsquare. More strongly, the presence of both patterns at two distinct primes proves the two squareclasses linearly independent over F_2: any relation R_q^i R_(q^2)^j in Q^2, i,j in {0,1}, has trivial local character at both primes, forcing i=j=0. It is not sufficient merely to prove that both factors are nonsquares.

## 3. Uniform weighted-density-one full-rank theorem

Fix a reduced arithmetic progression q=a mod M and K>=1. For any of the four patterns sigma, count distinct second-band primes p_r from the pool of section 2 realizing sigma. Let E_K consist of prime q in the progression for which at least one of the four patterns occurs fewer than K times. Then, unconditionally,
    lim_(T->infinity) sup_(U>=0)
    [sum_(exp U<=q<exp(U+T), q in E_K) (log q)/q] /
    [sum_(exp U<=q<exp(U+T), q=a mod M prime) (log q)/q] = 0.
The same holds after restricting both numerator and denominator to the third dyadic quarter. Hence on weighted-density-one hard-quarter prime roots in every fixed reduced progression the two actual norm squareclasses have rank two, with arbitrarily many witnesses for EACH ordered sign pattern. The conclusion also holds for relative harmonic density (weight 1/q, U=0). No GRH, growing-modulus estimate, or independence of three logarithmic frequencies is assumed.

Proof (extension of #55). Discard the finitely many r dividing M. Fix a finite set J of remaining pool indices and one sigma. Write v=log q. The band of p_r is the periodic condition
    (2v/log p_r) mod 1 in [log 2/log p_r, log 3/log p_r),
up to the bounded initial cutoff e>=1. Its continuous mean is lambda_r=log(3/2)/log p_r. For distinct r,s the two frequencies 2/log p_r and 2/log p_s are rationally independent by unique prime factorization. Thus their joint continuous band fraction is lambda_r lambda_s in long windows, uniformly in U: integrate nonconstant Fourier monomials (error bounded by 2/(T*absolute angular frequency)), and approximate interval indicators from above and below by continuous functions and trigonometric polynomials.

For every fixed modulus B and reduced class d the classical PNT in AP gives theta_(B,d)(x)=x/phi(B)+o_B(x). Partial summation on [X,Y) above a fixed X_0, with Chebyshev error bounded by epsilon*x, gives weighted prime mass log(Y/X)/phi(B)+O(epsilon*(2+log(Y/X))) (endpoint errors harmless). For finitely many fixed bands the intersection in a log window is a union of O(T+1) intervals uniformly in U, since its endpoints belong to finitely many fixed arithmetic progressions in v. Applying the weighted estimate on each interval and then letting epsilon->0 gives total discrepancy o(T), uniformly in U; the part below X_0 has bounded mass. In particular total prime mass in the prescribed progression equals T/phi(M)+o(T).

By the exact quarter balance and CRT, among reduced residue classes in q=a mod M the fraction realizing sigma at r is 1/4, and at distinct r,s jointly is 1/16. The finitely many excluded roots q=r,p_r and q=s,p_s contribute O(1) for fixed J. For the probability measure proportional to (log q)/q on the window in the progression, let I_r indicate both the band and sigma. Then uniformly in U
    E I_r = lambda_r/4 + o(1),
    E I_r I_s = lambda_r lambda_s/16 + o(1).
For S_J=sum I_r and mu_J=sum lambda_r/4, this gives Var S_J <= mu_J+o(1), E S_J=mu_J+o(1). Chebyshev implies for mu_J>K
    limsup_(T->infinity) sup_U Pr(S_J<K) <= mu_J/(mu_J-K)^2.
Since log p_r<r log 2, the sum of lambda_r diverges over primes r=1 mod 4, by the classical PNT in AP and partial summation. First let T->infinity at fixed J, then enlarge J; the bound tends to zero. The union bound over the four patterns proves the assertion.

For the hard-quarter restriction the continuous log-phase has positive mean delta=log(7/6)/log 2. The same fixed-modulus interval partial summation gives hard-quarter prime mass delta*T/phi(M)+o(T) uniformly in U. The weighted mass of the exceptional set intersected with this quarter is at most its unrestricted mass o(T); divide by the hard-quarter mass. This avoids any need for triple-frequency independence. Partial summation against 1/v gives the harmonic-density version. The theorem also gives bounded multiplicative gaps between hard-quarter prime roots exhibiting full rank, in each fixed reduced progression. It proves an infinite class outside any finite checked range, but does NOT identify which degrees beyond previous finite certificates are newly covered by all existing methods.

Explicit control: q=7, n=49 in the hard quarter; p=19 and p=23 are in Band 2 with e=1. At 19 the two seed residues are 5 and 18, signs (+,-). At 23 they are 20 and 4, signs (-,+). The checker independently evaluates the exact L F_n resultant mod each prime. The seed is already a known nonsquare degree; its purpose is rank validation.

## 4. Prime-square lift filter and a safe-prime cut

Let p!=q be an odd prime and B=ord_q(p). All valuations v_p(R_d) are multiples of ord_d(p), by the unramified local norm valuation formula. If p divides R_(q^2), necessarily
    p^B=1 mod q^2.                                            (L)
For p>n this is precisely the q-square specialization of #253: otherwise the lift defect is J=q, violating J(J+1)B<=q^2. For p<=n, let P=p^e be the largest p-power <=n, m=floor(n/P). We have m<q (if p<=q then m<p<=q; if p>q then P=p and n/p<q). Reduction of A is a scalar times H_m^P with H_m=sum_(i=1)^m X^i/i. Any primitive q^2 root at a zero has degree ord_(q^2)(p)<=m-1, since H_m/X has degree m-1. A failed lift gives degree qB>=q, impossible. At p=q the reduction of A is a nonzero multiple of X^n, and at p=2 it is a nonzero monomial, so both norm factors are units. Thus under the square hypothesis every odd-valuation prime in the common squarefree kernel belongs to the degree-only set
    W_q={p odd prime !=q : ord_q(p) odd, p^ord_q(p)=1 mod q^2}.
In the relative extension Q(zeta_(q^2))/Q(zeta_q), nonlifting unramified primes have relative residue degree q, and the harmonic support exclusion (L) is stronger than merely norm valuation divisibility by q. Lifting primes split in the relative extension; it gives no parity contradiction for their actual valuations.

**Small-prime cut theorem.** Suppose q-1 is a power of two, or q=2r+1 with r prime (safe prime). If p<=q^2, then simultaneous odd valuations in R_q and R_(q^2) are impossible. In fact simultaneous divisibility at p!=2,q with odd B is impossible.

Proof. If B=1 then (L) implies p=1 mod q^2, impossible below q^2. For the power-of-two case every odd B equals 1. In the safe-prime case with B>1 odd, B=r=(q-1)/2. If both factors vanish, H_m/X has two disjoint Frobenius orbits of degrees B and B, corresponding to orders q and q^2; degree m-1>=2B=q-1 contradicts m<q. The two unit cases at 2 and q were handled above. This does not require separate nonsquareness of either factor.

Consequently for such q, any odd valuation at ANY p<=q^2 in either actual norm proves the desired nonsquareness, without evaluating the other norm. If disc is square, the common squarefree kernel has no prime <=q^2; in particular it is either 1 or >q^2. For example, an independently established 1<sf(R_q)<=q^2 suffices. The safe-prime condition alone is not asserted sufficient.

Additional restriction: for safe primes q>=11, an odd-valuation p<=q^2 of R_(q^2) must satisfy q<p<=2q-3. Indeed B=r is necessary as above, and m-1>=r. If p<q then p>=r+2 from m<p; hence p>q/2 and e>=2 give m<=3, contradicting r>=5. Thus p>q, e=1, and p<=q^2/(r+1)<2q-1, proving the odd-prime bound. This is a support filter, not a guarantee of a witness.

## 5. Scope, limitations and handoff

- #235's exact complementary private-support algorithm is compatible with the cut; #251/#253/#255 constrain orbit populations. #256's genuine odd/odd local-square collision at composite root 3579 is not contradicted by a theorem for prime roots.
- #276/#283's approximately 5.346 constant gap for the pointwise GRH route is NOT closed. The rank theorem bypasses it only in the weighted-density-one sense, using unconditionally the fixed-modulus PNT in AP. #284/#290's low-conductor rank transfers do not apply directly to the two conductors q,q^2 at s=q; the sign involutions here give a different rank transfer without a small-conductor hypothesis. #269 treats distinct fixed multipliers of a common power, not the linked linear and quadratic exponents t,t^2 giving these two factors. #291's inflation families do not give prescribed prime-square coverage.
- #55 already proves weighted-density-one total second-band witness existence; #228 has an ordinary-count exceptional-set bound for the total. The new theorem strengthens factorwise rank, not either existing total-discriminant exception bound. It does not prove that the remaining exceptional set is empty or strictly reduce that bound. Fully split p>q^2 can still cancel, as permitted by #255. A universal private-support or independent unit witness remains missing.
- Exact hosted V8 arithmetic replay PASS: 372 reduced residue cells at nine pool primes, 144 direct modular resultant comparisons using the actual integer coefficients of L F_n (q<=29, p<=350, nonsingular Band 2), two rank-sign rows at n=49, and 66 direct small-prime safe-prime collision checks (q=5,7,11,23; odd residue degrees). The checker is emitted from the executed function; Node CLI/fresh checkout not run. No finite test is used as a proof of the analytic theorem. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareActualNormRank`: kernel-reduced second-band positions, mixed-rank Euler certificates, representative pool seed-order certificates, exact four-way balance counts, safe-prime factorizations, and the hard-quarter position of degree 49. The factorwise resultant identity, involution sign partition, weighted fixed-modulus PNT/second-moment theorem, and safe-prime orbit-degree proof remain unformalized. Local verification: PASS exact hosted/local V8 arithmetic replay (372 reduced residue cells, 144 direct modular resultant comparisons, two rank-sign rows, 66 safe-prime collision checks); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Candidate/draft only; no changes to Target, Result, graph, STATUS, route or verifier.

First formal goal: exact Legendre sign partition by the two involutions on ZMod r units, after the factorwise resultant identity, then fixed-modulus weighted PNT and second moment. The lift-filter specialization can use #253 once formalized; the safe-prime small-support proof uses only the leading-band reduction, finite-field orbit degrees and disjointness. First unresolved mathematical goal: a pointwise prime-square witness, including exceptional q for which all available mixed-sign tests fail and all permitted high-lifting common support remains.

Replay:
    node Yamamura/Research/check_prime_square_actual_norm_rank.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## 6. Concurrent review through #307

#304 independently proves full rank in explicit moving hard-quarter windows, with positive lower relative natural density. Credit that result; full rank on an infinite family alone is not the novelty of this branch. The distinct conclusion here is exact four-way balance at every prime in the #55 pool and the resulting weighted-density-one full rank in every reduced prime progression, uniformly in moving log windows, with arbitrarily many primes of EACH joint sign. #301 gives a more general small-common-support bound and a conditional GRH collision-mass obstruction; the safe-prime cut above is a specialization of its joint-band capacity and is independently also stated in #307. The range q<p<=2q-3 for small odd upper-norm support is the one-sided safe-prime specialization. #305 and #307 derive additional Teichmuller/Fermat quotient constraints; #306 gives finite-difference conductor character cuts for mixed conductors. None proves universal pointwise nonsquareness. No priority claim for overlapping rank-window or safe-prime cut results, and no natural-density-one claim for the present stronger factorwise theorem.

## Lean sign involution input

`Yamamura.Research.SignInvolutionInput` kernel-checks the algebra behind the two sign involutions: a square root of `-1` satisfies `u⁴ = 1`, multiplication by `u` is exactly four-periodic with the orbit `x, ux, −x, −ux` covering the four sign classes, negation is involutive, and `−t = t` forces `2t = 0` (fixed-point-freeness input in odd characteristic). The factorwise resultant identity, actual sign-transfer instantiation, fixed-modulus PNT/second moment, and orbit-degree/lift filter for the safe-prime cut remain unformalized.

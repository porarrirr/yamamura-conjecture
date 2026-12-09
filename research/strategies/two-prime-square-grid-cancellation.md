# Hard-quarter witnesses in every fixed two-prime exponent grid

Refs #1 (target/exploration; scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544341800), #51/#151/#163/#202/#231/#253/#255/#256/#260/#267/#283/#284/#289/#290/#291. Primary role: mathematical research. Candidate prose proof; not Lean-checked. Credit #51 for the reciprocal-character prime construction and #163 for the two-base Haar argument; the delta is the positive hard-quarter witness theorem in EVERY prescribed two-prime exponent grid, and explicit actual-conductor sign cancellation accounting.

## 1. Theorem (unconditional)

Fix distinct odd primes q,r, positive integers A,B, positive offsets a0,b0, and a finite excluded set E of primes. In the grid a=a0+A u, b=b0+B v (u,v>=0), write n=q^(2a) r^(2b). There exist an odd prime p outside E union {q,r}, a positive integer H divisible by A,B, and positive a1,b1 in the prescribed progressions, such that EVERY n from the subgrid a=a1+H i, b=b1+H j (i,j>=0) satisfying both

    (3/2) 2^k <= n < (7/4) 2^k,
    2 p^e <= n < 3 p^e, e>=1

has nonsquare rational discriminant. Such pairs have positive natural density in exponent boxes in the original grid, exactly

    (A B/H^2) * log(7/6)/log(2) * log(3/2)/log(p)

for this specified subgrid and the two bands (not necessarily the density of all witnesses). Relative to the hard-quarter pairs in the original grid this is (A B/H^2)*log(3/2)/log(p). They also occur in every sufficiently large axis-aligned square of progression coordinates u,v, with a side bound depending on the fixed data, not the position of the square. Hence infinitely many genuinely hard composite-square degrees above every finite cutoff are proved nonsquare. No RH or GRH.

### Proof: choose the local character

Put C=q*r and M=lcm(A,B). For i>=0 set L_i=M*2^i. Each C^(2L_i)+1 is 2 mod 8, so has an odd prime divisor t_i; for j>i, C^(2L_j)+1 is 2 mod t_i. Thus t_i are distinct, unbounded, and t_i=1 mod 4 (C^(L_i) is a square root of -1). Choose t=t_i outside the prime divisors of q*r. For odd prime t>=5, (2^t+1)/3 is an integer congruent to 3 mod 4, not divisible by 3 (LTE), hence has a prime factor p=3 mod 4. The element alpha=-2 mod p has exact order t: alpha^t=1, alpha!=1. Different t give different p, so choose i large enough that p is outside E union {q,r}; in particular p>=5.

Let c=q^(2a0) r^(2b0) mod t, nonzero. Moving both exponents by L_i multiplies n modulo t by C^(2L_i)=-1. At exponents with residues c,-c the values of G_n(alpha)= (1-alpha^n)/3 are nonzero and have opposite quadratic characters, since their ratio is -alpha^(-c), a nonsquare (alpha has odd order, p=3 mod4). Choose epsilon in {0,1} for the negative character. Set a1=a0+epsilon L_i, b1=b0+epsilon L_i and H=lcm(A,B,ord_t(q^2),ord_t(r^2)). The character stays negative on the entire specified subgrid.

### Proof: actual norms, not auxiliary-prime transfer

Let L_n=lcm(1,...,n), A_n=L_n F_n and R_d=Res(Phi_d,A_n)>0 for d>1|n. For square n the disc squareclass is that of P_n=product R_d (#151/#202). If 2p^e<=n<3p^e, A_n mod p is the nonzero scalar (L_n/p^e) times (X+X^2/2)^(p^e), since p^e is maximal. For all d>1|n, phi(d) even and Res(Phi_d,X)=1, hence

    R_d mod p = (L_n/p^e)^phi(d) * [2^(-phi(d)) Phi_d(-2)]^(p^e)
    chi_p(R_d) = chi_p(Phi_d(-2)).

The first display is in F_p and the second uses the ordinary Legendre symbol, with zero permitted. Since t is prime to n and alpha has exact order t, G_n(alpha) is nonzero, so every factor is a unit (also follows from the product identity). The product of these ACTUAL signs is chi_p(G_n(alpha))=-1. Thus P_n is not square in Q_p, hence not square in Q. This is NOT a claim that primes dividing an auxiliary cyclotomic value divide an actual norm. The auxiliary value was only used to choose the finite field and its element of prescribed order, and the band bridge then evaluates actual norms.

Equivalently, let M_{ell,d}=v_ell(R_d) mod 2. Since R_d>0 and p does not divide any R_d, let w_ell=0 or 1 according as (ell/p)=+1 or -1 (for ell!=p). The actual sign vector is w^T M. Our computation gives w^T M 1=1. Under the global square assumption M 1=0, a contradiction. In fact there must be an odd total valuation at some ell!=p with (ell/p)=-1. This excludes complete cancellation without denying the genuine local cancellations of #256; no support-budget estimate is needed for these subfamilies.

### Proof: hard quarter and density without conjectural log independence

For n on the subgrid the torus phases are (log n/log 2, log n/log p) modulo 1. For a nonzero integer character (h,k), write D=h/log 2+k/log p. Then D!=0 by unique factorization of powers of 2 and p. The two increments on the grid are 2H log(q) D and 2H log(r) D. They cannot both be integers: their ratio is irrational log(q)/log(r), and neither is zero. Thus the average of the character over rectangular exponent boxes tends to zero by factoring it into geometric sums. The bounds are uniform in the starting pair of indices because shifts only multiply by complex units. By Weyl's criterion (or approximation by trigonometric polynomials), phases equidistribute on the full two-torus, including uniformly for squares with arbitrary starting indices. No rational independence of three reciprocal logs is used.

The band rectangle is [log_2(3/2),log_2(7/4)) times [log_p 2,log_p 3); both intervals have positive length and boundary measure zero. This gives the claimed density and the uniform existence of a hit in sufficiently large subgrid boxes (discard finitely many n<p). Multiplying by the subgrid index fraction AB/H^2 gives the exact density in original coordinates. The same equidistribution for the original grid gives hard-quarter density log(7/6)/log 2. Every sufficiently large original square contains a sufficiently large subgrid square; after enlarging the bound to avoid n<p, this proves the stated bounded-hole property. The assertion is about exponent-box density, NOT natural density of integer degrees.

## 2. Exact factorwise cancellation theorem at p=11

Let q,r be distinct odd primes, both congruent to 2 or 3 modulo 5, and a,b>=1. For n=q^(2a)r^(2b) in the second base-11 band, every actual R_d is an 11-adic unit. The sign of EACH mixed conductor R_(q^i r^j) for 1<=i<=2a,1<=j<=2b is -1; the product of all mixed conductors is a square in Q_11. The pure q-block has character (-1)^a and the pure r-block (-1)^b. Therefore if a+b is odd the full actual product is nonsquare in Q_11. In particular this explicit family allows many individual negative mixed factors but cannot completely cancel.

Proof: alpha=-2 mod 11 has order 5. For positive odd t coprime to 5, put beta(e) in F_2 for the sign of G_t(alpha) where t=2^e mod 5. Direct calculation yields beta=(0,1,1,0) for e=0,1,2,3. The character is well defined since G_t(alpha)=(1-alpha^t)/3 never vanishes. It follows that beta(e+2)=1+beta(e) for every e modulo 4. Write q=2^u,r=2^v modulo 5, with u,v in {1,3}. The product formula G_t(X)=product_{d|t,d>1} Phi_d(X) and Mobius inversion give the mixed factor sign bit as

    beta(e)+beta(e-u)+beta(e-v)+beta(e-u-v), e=ui+vj mod 4.

If u=v this reduces to beta(e)+beta(e-2)=1. If u!=v this reduces to beta(e-1)+beta(e-3)=1. The actual character bridge in section 1 applies to every factor. There are 4ab mixed factors, an even number. The pure q-block sign is the character of G_(q^(2a))(alpha), namely beta(2ua)=a mod 2, and similarly b for r. So the full actual sign is a+b mod2. The two possible a+b odd parity grids each have joint torus density 1/4 times the band rectangle area, giving exact density among hard-quarter exponent pairs of log(3/2)/(2 log 11) (approximately 8.45%) for this specific sufficient criterion. No claim about all witnesses.

Explicit exact hard-quarter example (q,r,a,b)=(3,7,1,4), n=51883209=(7203)^2, k=25,e=7. It lies above the kernel-verified s<=6001 range of #250 (not necessarily above other computational ranges). The 11-unit product sign is -1. This example has 16 mixed conductors, all negative, and two pure blocks of opposite total signs. The proof includes arbitrarily large examples in this same fixed family.

## 3. Limits, and comparison with the cancellation program

#284 and #290 give low-conductor rank (conditionally uniform and unconditionally for fixed blocks), not independence of the entire divisor family. The equation M 1=0 is one relation; a rank-k low block does NOT imply k linearly independent high columns are required to cancel that single sum. A single high column equal to the sum of the k independent low columns would suffice. #253/#254 bound support at a fixed p, but at completely split p>n the common-defect-one capacity is only the double-root bound. #255 provides an abstract consistent split-support model; #256 exhibits actual local cancellation; #260/#267 add character cuts and #262 cross-index divisibility. Our exact sign computation excludes the all-one relation on the stated subfamilies, not all actual complete cancellations. Neither the analytic low-block rank nor the support budget gives a pointwise way to force the band rectangle for a specified pair (a,b). #163 in fact gives arbitrarily large hard-quarter degrees escaping any fixed finite set of local primes. This is consistent with the positive density and bounded holes proved here. #289 gives a separate moving-prime exceptional-set estimate; #291 gives fixed-prime inflation towers. No claim of priority for the underlying band or torus lemmas, nor of new finite-range coverage relative to all concurrent PRs.

Remaining obligation: for each prescribed hard-quarter composite square (including fixed two-prime exponent pairs outside our sufficient sets and pure prime-power squares), find a suitable actual character row or odd-valuation row. The universal assertion is still open.

## 4. Reproduction and handoff

Companion exact JS checker (hosted V8 run) verifies the sign table, all mixed sign identities for all four choices of q,r residues and all exponent pairs in the finite range, and the exact explicit hard-quarter example. It computes the cyclotomic sign bits from the product identity by independent recursive subtraction of proper divisor signs, then compares with the closed mixed formula. No numerical density experiment is used in the proof. It does not compute the full giant integer resultant.

Lean 4.36.0 now contains `Yamamura.Research.TwoPrimeSquareGrid`: kernel-reduced exact mod-11 character-table certificates, explicit hard-quarter/Band-2 scale arithmetic, full negative-sign Euler certificate, example factorization, and mixed-conductor parity. The second-band resultant bridge, cyclotomic sign recursion, finite-field character synthesis, prime construction, and two-dimensional equidistribution remain unformalized. Local verification: PASS exact V8 replay (20,736 mixed-conductor signs and the explicit hard-quarter witness); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal obligation: combine #51's second-band resultant bridge with cyclotomic resultant multiplicativity and the finite character table; then formalize prime construction and two-dimensional Fourier equidistribution separately. Replay:
    node Yamamura/Research/check_two_prime_square_grid.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
No fixed Target, Result, proof graph, route or verifier edits. Draft candidate, no formal/linked promotion.

## Lean sign input

`Yamamura.Research.BlockSignCancellationInput` kernel-checks the block-sign algebra: `(-1)^a·(-1)^b = (-1)^(a+b)`, its collapse to `-1` for odd `a+b` and `1` for even, and the cancellation obstruction that odd `a+b` makes the combined sign distinct from `1` both in `ℤ` and in `ZMod p` for odd primes. The second-band bridge, cyclotomic factor multiplication, reciprocal prime construction and Fourier equidistribution remain unformalized.

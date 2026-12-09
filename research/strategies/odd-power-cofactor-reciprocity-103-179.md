# Odd-power cofactor reciprocity: four new fixed primes and a uniform extension

Role: mathematical research; orbit valuation parity arithmetic is Lean verified, while wild-fiber valuation integrality is not, target/exploration, refs #1, #40, #42, #113, #116, #121, #125. This is a standalone prose proof candidate with exact arithmetic certificates; no graph state promotion, route selection or Target.lean change. The whole-fiber argument and exponent-one identity formula come from #125 and related parallel work, not a novelty claim.

## Claims

Let p belong to {103,107,151,179}. For every prime q distinct from p and every positive odd integer b, disc(F_(p q^b)) is not a rational square. Also disc(F_(p^2)) is not a rational square. In particular all prime cofactors (including q=p for b=1) are covered. The published alternating-group containment then implies the corresponding Galois-group assertion. No bound on q or b.

More generally, for each listed p, every n=m p^a with m odd, p-free, a positive odd, and ord_r(p) even for every prime r|m, satisfies the conjecture. This includes arbitrarily many composite cofactors. Degrees not 1 mod 4 use the published result. The case m=1 is included by the published odd-prime-power result.

The odd-power cofactor extension is a general criterion beyond the exponent-one theorem of #125: for any prime p=3 mod4 it suffices that (i) no p-free m=3 mod4 has H_m=-p mod p^2, (ii) the reduced numerator of H_p is squarefree, (iii) for every prime q=3 mod4 dividing that numerator with (q/p)=-1, H_p+q is not zero mod q^2. Condition (i) can be weakened to m an odd power of a prime distinct from p; condition (ii) can be weakened to v_q(H_p)<=1 for the oriented q only. Here H_m=sum_(k=1)^m 1/k; congruences in Z_p require integrality.

## Local lemma (explicit hypotheses)

Let l be an odd prime, n=m l^a odd, l not dividing m, a>=1, and suppose ord_r(l) is even for every prime r|m. Let h=floor(log_l m) and A=l^(h+a) F_n. Its coefficients are l-integral. The published discriminant formula gives

    v_l(disc F_n) = a-(h+a)(n-1) + v_l(Res(G_n,A)),
    G_n=1+X+...+X^(n-1).

As n is odd, only a and the resultant valuation matter modulo 2. In a p-adic splitting field (here p=l), every n-th root is uniquely eta xi with eta^m=xi^(l^a)=1. For eta!=1, the product over ALL xi is the resultant Res_X(X^(l^a)-1,A(eta X)), in the unramified field Q_l(eta). It is nonzero by the published irreducibility (so F_n is separable), integral, and has integer valuation. Frobenius orbits of eta have degree ord_d(l) for d=ord(eta)>1, a multiple of ord_r(l) for any prime r|d. Therefore each whole orbit contributes an even integer, irrespective of depth or fractional valuations of individual factors. No assertion that each individual factor has integer valuation is required.

For a=1, the omitted point eta=xi=1 leaves l-1 identity roots. Grouping indices modulo l, for xi^l=1,

    A(xi)=l^h(H_m+l)+l^(h+1) S(xi),
    S(X)=sum_(r=1)^(l-1) X^r sum_(j=0)^(m-1) 1/(jl+r).

The coefficients of S are integral, S(1)=0 mod l and S'(1)=m(l-1) mod l is nonzero. For xi!=1, v_l(xi-1)=1/(l-1). Thus the linear term in S(1+(xi-1)) uniquely minimizes the valuation, equal to 1/(l-1). The two terms in A(xi) have respectively integer and noninteger valuation (the first may be infinite), so there is no cancellation. The identity fiber contributes an even valuation if v_l(H_m+l)<=1, and an odd valuation otherwise. In particular

    v_l(disc F_(ml)) = 1 + [v_l(H_m+l)>=2] mod 2.

For a>=2, the indices divisible by l^a contribute exactly l^h H_m for any xi^(l^a)=1. The layer divisible by l^(a-1) but not l^a contributes l^(h+1) times a sum of l-integral terms whose residue in the splitting field is m sum_(r=1)^(l-1) 1/r=0: all l-power roots of unity reduce to 1. All remaining layers and the constant have valuation >=h+2. Consequently

    v_l(A(xi)-l^h H_m)>h+1.

If v_l(H_m)<=1, all l^a-1 nontrivial identity roots have valuation h+v_l(H_m), an integer. Their total is even; hence v_l(disc F_n)=a mod2. For odd a this certifies nonsquareness. No assertion is made for arbitrary deeper identity singularities.

## Applying quadratic reciprocity with arbitrary odd exponents

Take distinct odd primes p,q with p=3 mod4 and b odd. If q=1 mod4 then n=p q^b=3 mod4 and the published theorem applies. If q=3 mod4, reciprocity makes exactly one of (p/q), (q/p) equal to -1.

* If (p/q)=-1, apply the local lemma with l=p, m=q^b, a=1. The order of p modulo q is even, so every nonidentity tame orbit has even degree, including those of order q^j for j<=b. Condition (i) rules out the identity obstruction, since m=3 mod4 and p does not divide m.
* If (q/p)=-1, apply with l=q, m=p, a=b. For b=1, if q does not divide the reduced numerator of H_p, then H_p cannot cancel q to order 2 (its valuation is <=0); otherwise condition (iii) rules out cancellation. For odd b>=3, condition (ii) implies v_q(H_p)<=1, irrespective of the denominator, and the local lemma certifies odd valuation.

This proves the claimed uniform criterion. The prime q=2 is in the published even-degree case. The diagonal q=p is deliberately excluded from the odd-power statement: b=1 is separately certified below, b>=3 yields even powers of p and is not proved by this method.

For the composite-cofactor extension, the complete tree additionally rules out every p-free m=3 mod4 with v_p(H_m)>=2. Apply the local lemma directly with l=p for odd a>=3, and condition (i) for a=1. If m=1 mod4 then n=3 mod4.

## Complete harmonic trees and exact verification

The replay file Yamamura/Research/check_odd_power_cofactor_reciprocity.py uses Python standard library only. The recurrence

    H_(pu+r)=H_u/p+U(pu+r), 0<=r<p,
    U(N)=sum_(1<=k<=N,p not dividing k) 1/k

implies that every positive index with v_p(H_m)>=1 lies in the tree rooted at 1<=m<p with H_m=0 mod p. For u>=1 with v_p(H_u)<=0 the child cannot be integral. For positive nodes, the child is selected exactly when H_u/p+H_r=0 mod p, since U(pu+r)=H_r mod p. Thus an empty generation excludes ALL further positive nodes, not just a bounded range.

For fast exact arithmetic, write h=floor(log_p m), then p^h H_m=sum_(j=0)^h p^(h-j) U(floor(m/p^j)). Compute U(N) mod p^K from N=Bp+r by expanding each inverse (bp+s)^(-1) in the finite geometric series through power K-1, summing complete and partial blocks. Power sums are computed with the telescoping binomial formula. The checker independently compares p^h H_m modulo p^(h+3) to direct exact modular summation for every 1<=m<=3p.

| p | positive nodes | nonempty generations | p-free m=3 mod4 with H_m=-p mod p^2 | p-free m=3 mod4 with H_m=0 mod p^2 |
|---|---:|---:|---:|---:|
|103|63|13|0|0|
|107|3|2|0|0|
|151|7|3|0|0|
|179|3|2|0|0|

The reduced numerator of each H_p is fully factored into DISTINCT primes in the checker. All primes are independently certified: trial division below 10^6; recursively certified full factorization of N-1 and a Lucas witness otherwise. For every prime divisor ell of a claimed prime N, the tests force a witness of order N-1 modulo ell, so ell>=N. No probable-prime oracle enters the replay.

There is exactly one eligible oriented prime divisor q for each p:

| p | q | (numerator + q*denominator) mod q^2 |
|---|---|---|
|103|140296767067462385248181758419325329763|10393003158068590334839469475515145509484871801213433106930763771443562429927|
|107|3110651|398353077711|
|151|3615743|350300413326|
|179|5355107|1191961136488|

All residues are nonzero. This certifies (iii); squarefree factorization certifies (ii).

## Diagonal n=p^2

Take an auxiliary prime l>3 with l not dividing n and Q=l^e, 2Q<=n<3Q, Q<=n<lQ. Mod l, Q F_n reduces to X^Q+X^(2Q)/2. Frobenius permutes the nontrivial n-th roots; their product is 1. The product of 1+z/2 over those roots is (2^n+1)/(3*2^(n-1)). Since n is odd and n-1 even, the powers in the denominator are squares. Thus the nonzero nonresidue u=n(2^n+1)/3 mod l is a certificate.

|p|l|Q|u|
|---:|---:|---:|---:|
|103|61|3721|7|
|107|71|5041|31|
|151|89|7921|59|
|179|23|12167|20|

The replay checks every band hypothesis and Euler's criterion.

## Extension of #125 and remaining obstruction

The criterion also offers a route to upgrade the nine exponent-one fixed multipliers of #125 to odd-power distinct prime cofactors, conditional on review of its certificates: its harmonic numerators have distinct listed prime factors, and its only exponent-one harmonic node in the relevant class is 44674823 for p=19. That integer equals 4721*9463 (coprime factors greater than 1), so cannot be a prime power. This is an algebraic consequence of the published-in-PR data, not a separate independent replay of those nine trees here. No additional coverage is counted as independently certified.

Discovery over p=3 mod4 in [83,199] produced the four certified primes. For 83,127,167 the exploratory tree run had a depth cap of 20 or node cap of 50000 and did not terminate within that cap; no infinite-tree conclusion. For 131,139,163,191,199 the trees terminated but factorint with limit 100000 left a composite residual. No claim is made for these five primes. The current approach does not settle even exponents, pairs both 1 mod4, or arbitrary primes with unresolved harmonic congruences.

## Replay and formal handoff

Equivalent local script executed with Python 3.13.5, standard library only, using /usr/bin/time: 76 positive nodes, 1620 independent direct harmonic checks, 4 complete squarefree factorizations, 33 recursive Lucas certificate nodes, 97 distinct certified primes (including small primes), 4 nonzero reverse congruences and 4 second-band witnesses. Wall 1.44 s, peak RSS 96776 KiB. Discovery used SymPy 1.14.0 factorint and isprime, not part of the deterministic replay. The uploaded script has equivalent code with certificate dictionary formatting compacted.

Lean/lake/elan unavailable in the local execution environment. Cache, repository tests, and verifier NOT RUN. Candidate status only; no final theorem or graph changes. First formal obligation: prove the whole wild-fiber orbit lemma in Lean (using unramified tame extensions and integer norm valuations), then formalize the identity-layer cancellation bound for a>=2 and reciprocity dispatch. The next commands from a fresh checkout are:

    lake exe cache get
    python3 Yamamura/Research/check_odd_power_cofactor_reciprocity.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

References: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf (discriminant formula, published containment and degree cases); #125 for the oriented exponent-one result and prior complete harmonic trees; #113/#116/#121 for even-degree orbit parity; #117 for formal discriminant-to-Galois bridge. No literature priority claim.

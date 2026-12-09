# Common-conjugate norm certificates for prime multipliers

Refs #1 (target/exploration), #54, #95, #98, #109. Primary role: mathematical research. Candidate, not Lean verified.

## Exact claims

Let m belong to {17,19,23,29,31}, L=lcm(1,...,m), H_m=F_m-1, A=L H_m, G_m=1+X+...+X^(m-1), P_m=Res(G_m,A), Y_m=A(1). Then:

1. Every prime q>m dividing P_m satisfies q≡1 (mod m). For such a prime, G_m and A have at most one common root over the algebraic closure of F_q, except possibly (m,q)=(29,59), where there are at most two, mutually inverse.
2. For every prime q with q not congruent to 1 modulo m, disc(F_(mq)) is nonsquare. More generally for a positive odd exponent a, q>m, q not congruent to 1 modulo m, q not dividing Y_m, disc(F_(m q^a)) is nonsquare.
3. For a=1 the only remaining possible exceptions among prime q satisfy simultaneously q>m, q≡1 mod m, q|P_m, and mq≡1 mod 4. In particular for m=17,29 these are in residue class 1 mod 4m; for m=19,23,31 they are in residue class 2m+1 mod 4m (which is 3 mod 4). This is a necessary restriction, not a claim that those exceptional discriminants are squares.

The Galois consequence uses the published alternating-group containment and irreducibility for n>1 (Cullinan--Gajek-Leonard 2025, literature.md). Neither the containment nor the new norm certificate has been formalized here.

## Proof of the split-prime restriction

For each 2≤r<m put B_r=A(X^r) modulo G_m, and compute the integer
C_r=gcd(|P_m|, |Res(G_m,A+B_r)|, |Res(G_m,A+2B_r)|, |Res(G_m,A+3B_r)|).
Remainders do not change the resultants since G_m is monic. Define C'_r by stripping all prime factors ≤m. Exact integer resultants give the following full certificate table (every unlisted r gives 1):

| m | r | C'_r |
|---|---|---|
|17|all|1|
|19|all|1|
|23|all|1|
|29|28|3481=59²|
|29|all other|1|
|31|all|1|

Proof of why this suffices: if q>m divides P_m, the reduction of G_m and A shares a root z in an algebraic closure of F_q. Since m is prime and q≠m, z is a primitive m-th root of unity. If A(z^r)=0 too, then all four resultants vanish modulo q, so q|C'_r. If q≠1 mod m, choose r=q mod m; the Frobenius identity A(z^q)=A(z)^q gives precisely this simultaneous vanishing. The sole exceptional table entry would require q=59 and r=28 for m=29, but 59≡1 mod 29, a contradiction. Thus q splits completely, independently of any factorization of P_m. Moreover any two distinct primitive roots are z and z^r for some 2≤r<m, so the same table bounds their number by one, except for 29,59 where only r=-1 is possible and hence at most two. The exceptional common roots are in fact 16 and 48 modulo 59 (direct gcd X²-5X+1); this extra observation is not needed.

The common-root uniqueness is stronger than an orbit-degree bound: it also controls multiplicity of distinct singular tame fibers at split primes. It does not assert valuation one for the norm or the discriminant.

## Discriminant consequence

For q>m and n=m q^a, a≥1, reducing q^a F_n coefficientwise modulo q gives H_m(X)^(q^a), while G_n reduces to G_m^(q^a)(X-1)^(q^a-1). Therefore q^a F_n has nonzero normalized resultant with G_n mod q if q divides neither P_m nor Y_m. Since F'_n=G_n and the leading coefficient of F_n is 1/n,
disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n).
The normalized resultant is a q-unit, hence v_q(disc(F_n))=a-a(n-1)=a(2-n), odd for odd a (n odd). This proves claim 2 for q>m excluding Y_m. The exceptional pair (29,59) has degree 3 mod 4 for odd a and is already covered by the published sign case.

For a=1 use Proposition 1 for n not 1 mod 4, including q=2. All q≤m or q|Y_m with mq=1 mod 4 are exhausted by the following exact table. The script verifies complete factorization of Y_m by trial division:
- 17: 37*1138979
- 19: 3*37*7440427
- 23: 3²*5*761*583859
- 29: 43²*4990290163
- 31: 109*2667653736673

For each row (m,q,p,b,v), p is a prime not dividing n=mq; write e=floor(log_p n), b=floor(n/p^e). Reduction of p^e F_n is H_b(X)^(p^e). Since n-1 and the resultant leading-coefficient correction are even, for n=1 mod4 the normalized discriminant character equals that of v=n Res(monic(H_b), G_n mod monic(H_b)) mod p. Each v below is nonzero and a quadratic nonresidue. Binary doubling evaluates G_n in the quotient without constructing the full degree-n polynomial.

|m|q|p|b|v|
|---|---|---|---|---|
|17|5|13|6|5|
|17|13|19|11|10|
|17|17|7|5|5|
|17|37|7|1|6|
|19|3|5|2|2|
|19|7|5|1|3|
|19|11|7|4|5|
|19|19|29|12|26|
|19|7440427|5|2|3|
|23|3|7|1|6|
|23|7|3|1|2|
|23|11|5|2|3|
|23|19|3|1|2|
|23|23|29|18|12|
|23|583859|5|1|2|
|29|5|7|2|5|
|29|13|3|1|2|
|29|17|5|3|3|
|29|29|19|2|13|
|31|3|5|3|3|
|31|7|5|1|2|
|31|11|3|1|2|
|31|19|11|4|7|
|31|23|5|1|3|
|31|31|37|25|18|

This proves claims 2 and 3 at the mathematical-candidate level without factoring the very large P_m. In particular it sharpens the residual cofactors of #109 and extends the restriction to three further multipliers. It is not a pointwise proof for q≡1 mod m dividing P_m, nor a full proof of Yamamura.

## Verification and handoff

Standalone exact replay of the committed script content passed with Python 3.13.5 / SymPy 1.14.0 (2.17 seconds, peak RSS 130928 KiB): 109 conjugate cells, 327 auxiliary integer resultants, five base norms (113,150,214,346,415 decimal digits), five fully trial-division-checked Y factorizations, 25 local witness searches. The code runs with no factorization of P_m. Independent direct modular gcd at 29,59 confirms the two inverse roots. Lean/lake/elan absent locally; cache, repository unit tests and verifier not run.

Replay: `python3 Yamamura/Research/check_frobenius_common_norm.py`. First unresolved formal goal: establish the common-root resultant divisibility lemma over Z and reduction mod q, then the finite gcd certificates and normalized resultant identity. Next commands: `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. No changes to Target, graph, route or existing work. Next mathematical goal: exploit the unique singular tame root at split primes, analyze the normalized q-adic unit and/or combine another local prime; alternatively factor the remaining explicit cofactors. Neither uniqueness nor the table is sufficient on its own to eliminate the split case.

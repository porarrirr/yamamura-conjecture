# Minus-even cyclotomic second-band witnesses

Role: mathematical research. Refs #1 (target/exploration), #151 (second-band bridge), #177 (plus-one primitive candidates), #170. No target, route, graph or Result changes. All claims below are mathematical proof candidates, not Lean-checked declarations.

## Local bridge, including ramification

Let n=s²>1 with odd s, p>=5 prime, e>=1, 2p^e<=n<3p^e. Write G_n=F'_n=1+X+...+X^(n-1), and P=p^e. Since n<p^(e+1), P F_n is p-integral, and its reduction is X^P+(1/2)X^(2P). The monic resultant Res(G_n,P F_n) reduces to 2^(-(n-1))G_n(-2) by multiplicativity, Res(G_n,X)=1, and X^P+2=(X+2)^P in characteristic p. This includes repeated roots of G_n when p|n. Thus its reduction is 2^(-(n-1))(1+2^n)/3. The discriminant identity D_n=n Res(G_n,F_n) holds because n=1 mod4. Since n and P^(n-1) are rational squares, if the reduction is a nonzero nonsquare then D_n is a nonsquare, even if p|n. No unramified hypothesis is needed for this square-degree unit test.

## Theorem A: minus-two primitive candidates for every odd square

For every squarefree r>1 dividing n-2, there is a prime p=3 mod8 with ord_p(-2)=r. Distinct r produce distinct primes. Every such p is a second-band witness if 2p^e<=n<3p^e for some e>=1. In particular at least 2^omega(n-2)-1 distinct candidate primes exist.

Proof: n-2 is odd and not divisible by 3, as squares mod3 are 0 or 1. Every prime q|n-2 satisfies (2/q)=1, hence q=1 or 7 mod8. Set B_r=Phi_(2r)(2)=Phi_r(-2) (r>1 odd); by Mobius inversion B_r=product_{d|r}(2^d+1)^mu(r/d). For squarefree r, the d=1 term is 3 or its inverse mod8, both 3, and all other terms are 1 mod8. Hence B_r=3 mod8. Any prime p|B_r is odd and (-2)^r=1 mod p, so (-2/p)=1 and p=1 or 3 mod8. There is therefore at least one p=3 mod8 to odd multiplicity. Such p cannot divide r, all of whose prime factors are 1 or 7 mod8. The cyclotomic factorization modulo p is separable for p∤r, so ord_p(-2)=r. In particular p≠3 because r>1 and -2=1 mod3. Since n=2 mod r and n is odd, (1+2^n)/3=(1-(-2)^n)/3=-1 mod p. Its character is -1 at p=3 mod8. Apply the local bridge.

The candidates are disjoint from the primitive plus-one candidates in #177: gcd(n-2,(n+1)/2)=1, since this gcd divides 3 and 3∤n-2. Each nontrivial order is unique. Thus the combined lower bound is 2^omega(n-2)+2^omega((n+1)/2)-2 (assuming the plus-one construction of #177).

For each fixed admissible squarefree r supported on primes 1 or 7 mod8 and a resulting p, choose an odd residue s modulo 2r solving s²=2 mod r by CRT. For every sufficiently large e the interval [sqrt(2p^e),sqrt(3p^e)) contains a representative of that residue, proving an infinite family of distinct witnessed odd square degrees. This applies also in the dyadic hard third quarter infinitely often: e log_2 p is dense mod 1 by irrationality, so for infinitely many e the left endpoint 2p^e has dyadic fractional logarithm strictly inside (log_2(3/2),log_2(7/4)). Choose a fixed smaller open interval with positive margins, then take the next admissible square root in the progression; its relative difference from sqrt(2p^e) tends to zero. No pointwise coverage inferred.

## Theorem B: general even-shift Jacobi construction

Let k>=2 be even, A=(2^k-1)/3 (odd, A=1 mod4), and r>1 squarefree, 3∤r, with every prime q|r satisfying q=1 mod k. If n=s² odd and n=k mod r, there exists p>=5 dividing B_r with ord_p(-2)|r and (-A/p)=-1. Whenever that p is in band two, D_n is nonsquare. If r is prime, p∤r automatically: a nonprimitive prime would have p=r and ord_p(-2)=1, forcing p=3. More generally if all q|r have (-A/q)=1 then any negative-character p is primitive. The construction does not require r prime unless using this exact-order assertion.

Proof: every divisor d|r satisfies d=1 mod k, so 2^d=2 mod (2^k-1), and C_d=(2^d+1)/3 is an integer equal to 1 mod A. The expression for B_r as the product of C_d^mu(r/d) is valid because the Mobius exponent sum vanishes. Thus B_r=1 mod A; inverses of the denominator terms exist modulo A. Also B_r=3 mod8 as above, and 3∤B_r by LTE v_3(2^d+1)=1+v_3(d)=1 for d|r. Quadratic reciprocity for Jacobi symbols gives (-A/B_r)=(-1/B_r)(A/B_r)=-1 because A=1 mod4 and B_r=1 mod A (A=1 treated directly). Therefore a prime divisor p of B_r has (-A/p)=-1. Since B_r divides 2^r+1, (-2)^r=1 mod p. The condition n=k mod r yields (1+2^n)/3=(1-2^k)/3=-A mod p. Apply the local bridge. For the prime-r primitive assertion, the standard reduction of cyclotomic polynomials in characteristic r gives Phi_r(T)=(T-1)^(r-1). If p=r, then r divides -3, contradiction.

## Exact examples and limits

n=121,6241,38025 use r=7,367,809 and p=43,2203,14563, respectively, with e=1. In each case (n+1)/2 is prime, so all exact-order plus-one candidates have p>=2*((n+1)/2)+1>n; the minus-two route supplies an admissible witness instead. These are new certificates relative to that restricted route, not previously unresolved degree claims.
Ramified: n=473²=223729, r=7,p=43,e=3.
General even shifts: (n,r,p,k,e)=(7921,13,2731,4,1), (103041,17,43691,4,1), (7225,29,59,4,2), (363609,19,174763,6,1), (90601,17,43691,8,1), (19321,41,83,10,2).

Admissibility is essential. At n=49, n-2=47 is prime, and each primitive candidate for r=47 satisfies p>=95>n/2. Thus Theorem A's candidate construction alone is not pointwise. More generally every prime candidate for order r is >=2r+1; r>=n/4 rules out the band. No claim that these conditions resolve all odd squares. Next mathematical goal: a degree-dependent selection or a complementary argument guaranteeing some admissible negative-character prime (even allowing all shifts). Merely increasing candidate counts does not settle it.

## Reproduction and formal handoff

Run python3 Yamamura/Research/check_minus_even_cyclotomic.py (SymPy). Local equivalent script PASS: 100 squarefree minus-two indices, 816 general Jacobi congruences, eight exact factorization audits, ten witnessed degrees, 22 independent full finite-field resultant comparisons. These finite tests corroborate but do not prove the universal statements. Lean/lake/elan absent; git ls-remote failed DNS; cache, project unit tests, and verifier NOT RUN. First formal obligation: Phi_r(-2)=3 mod8 for odd squarefree r>1 via the integral Mobius product, then exact multiplicative order; second obligation: combine with #151's band-two bridge, removing p∤n using the rational-square multiplier for n=s². Next: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Submit draft, no formal or linked graph promotion.

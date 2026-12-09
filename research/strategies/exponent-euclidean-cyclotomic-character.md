# Exponent-Euclidean Jacobi recursion and nonsquarefree second-band orders

Refs #1 (target/exploration), #151, #177, #186, #188. Primary role: mathematical research. Mathematical proof candidate, not Lean-verified. No target, Result, graph or active-route changes. Delta: compute exact primitive cyclotomic characters for arbitrary odd orders without constructing exponentially large cyclotomic values, and a uniform new prime-power-order candidate family.

## 1. Exact exponent-Euclidean Jacobi algorithm

For positive odd n,r define C_n=(2^n+1)/3 and J(n,r)=(C_n/C_r), the Jacobi symbol, with denominator 1 allowed. The integer gcd identity gcd(2^n+1,2^r+1)=2^gcd(n,r)+1 for odd n,r follows by the ordinary exponent Euclidean algorithm (or from the gcd of 2^(2n)-1 and 2^(2r)-1 and the odd-exponent factorization). Hence gcd(C_n,C_r)=C_gcd(n,r), so J=0 if gcd(n,r)>1. Otherwise J is a sign.

For all odd t>1, C_t=3 mod 8. Thus the Jacobi supplementary law gives (2/C_t)=-1, and reciprocity gives J(n,r)=-J(r,n) for n,r>1 (coprime). The base n=1 or r=1 is J=1.

The congruence 2^(2r)=1 mod 3C_r shows C_(n+2r)=C_n mod C_r, by taking the numerator difference first and dividing by 3 as an integer. Similarly for 0<n<2r,
    2^n C_(2r-n) = C_n mod C_r.
Thus J(n+2r,r)=J(n,r), and J(2r-n,r)=-J(n,r) for r>1 and coprime n,r. These identities do not require 3 invertible modulo C_r.

Reduce n modulo 2r, reflect it into [1,r] and adjust the sign. If n=1, stop. If 1<n<r<2n, reciprocity and reflection cancel their signs:
    J(n,r)=J(2n-r,n).
Writing d=r-n, repeat this identity in one step with k=floor((n-1)/d), replacing (n,r) by (n-kd,r-kd), without changing the sign. The hypotheses hold before each repeated step, and the final smaller argument lies in [1,d]. If r>=2n, swap with a minus sign. Termination follows because the maximum argument decreases after each such step (for a swap, after the following fold). In fact the batched close-argument step decreases r to at most 2r/3: if d<=r/3 use r_new<=2d; if d>r/3 use r_new<=n=r-d. In the other branch the next folded denominator is at most r/2. This gives logarithmically many arithmetic iterations, including near-diagonal inputs such as r=10^100+1. The algorithm operates on the exponents rather than on integers of exponential bit length.

## 2. Arbitrary odd primitive cyclotomic orders

Let r>1 be odd (not necessarily squarefree), gcd(n,r)=1, B_r=Phi_r(-2)=Phi_(2r)(2). The integral Mobius formula is
    B_r=product_{d|r} C_d^mu(r/d).
The signs and factors of 3 cancel because sum mu(r/d)=0. All C_d are coprime to C_n, so by multiplicativity the Jacobi symbol (C_n/B_r) equals the product of J(n,d) over d|r with mu(r/d)!=0; negative exponents give the same sign.

If p divides B_r and p does not divide r, separability of X^r-1 modulo p implies ord_p(-2)=r. For p|r, write r=p^a m, p not dividing m. The identity Phi_(p^a m)(X)=Phi_m(X^(p^a))/Phi_m(X^(p^(a-1))) reduces modulo p to Phi_m(X)^phi(p^a); it follows that ord_p(-2)=m. As m|p-1, any such p is the largest prime factor P of r. The nonprimitive factor occurs iff ord_P(-2)=r/P^v_P(r), including m=1 for P=3. Its valuation is exactly one: in the cyclotomic factorizations of (-2)^(mp^a)-1 and (-2)^(mp^(a-1))-1, the only new factor divisible by p is Phi_(mp^a)(-2), by the same order argument, and odd-prime LTE gives difference 1. This proves the correction for arbitrary prime powers and mixed orders.

Set E_r=P if that order condition holds, otherwise E_r=1. The primitive integer B_r/E_r has only exact-order primes, all >=5. Its character is
    K(n,r)=(C_n/(B_r/E_r)) = product_{d|r,mu(r/d)!=0} J(n,d) * (C_n/E_r).
For E_r=P the last symbol can be evaluated using ( (2^n mod 3P)+1 )/3 as a representative modulo P. This is valid for P=3 too and avoids constructing C_n. Given the factorization of r, this uses at most 2^omega(r) exponent-Jacobi evaluations and a modular-order test; no factoring or constructing B_r is needed. Factorization of r itself is not claimed to be polynomial-time.

If K(n,r)=-1, there is an odd-valuation prime divisor p of B_r/E_r with (C_n/p)=-1 and exact ord_p(-2)=r. This is a candidate-existence statement, not yet admissibility.

## 3. A new infinite prime-power-order family with fixed negative class

For every prime q=3 mod 4 and integer a>=2, put r=q^a. Then
    B_r=(2^r+1)/(2^(r/q)+1).
Since r/q>=3, B_r=1 mod 4. The exponents r and r/q are opposite modulo 4; modulo 5, numerator and denominator are 3 and 4 in some order. Hence B_r=2 or 3 mod 5, and quadratic reciprocity gives (-5/B_r)=(B_r/5)=-1. If q=3, the nonprimitive factor 3 has (-5/3)=+1; otherwise the nonprimitive correction is 1 because ord_q(-2)!=1. Therefore (-5/(B_r/E_r))=-1. At least one primitive prime p of odd multiplicity has (-5/p)=-1, ord_p(-2)=q^a. These primes are distinct as (q,a) varies. In particular this construction works for nonsquarefree orders where the mod-8 argument in #177/#186 cannot be reused.

Let n=s²>1 be an odd square with s=+/-2 mod r. Then n=4 mod r, so (-2)^n=16 mod p and 2^n=-16 mod p. Consequently C_n=-5 mod p, and every selected p has negative C_n character. The number of distinct potential primes from this construction for fixed n is at least sum_{q|n-4,q=3 mod4} max(0,v_q(n-4)-1); for an odd prime power q^a, n=4 mod q^a implies s=+/-2 mod q^a since the two odd factors s-2,s+2 are coprime. This is a count before imposing the band condition, not a count of actual witnesses.

Suppose additionally 2p^e<=n<3p^e for e>=1. The established second-band bridge (#151; independently reproduced here) is: G_n=1+X+...+X^(n-1); p^e F_n reduces to (X(X+2)/2)^(p^e) mod p, and Res(G_n,p^e F_n) reduces to 2^(-(n-1)) C_n. This follows by multiplicativity of monic resultants and Frobenius without requiring G_n separable. Since disc(F_n)=n Res(G_n,F_n) for n=1 mod4, both n and p^(e(n-1)) are rational squares, and the nonzero negative character of this resultant proves disc(F_n) nonsquare in Q, even if p divides n.

For any fixed selected (r,p), infinitely many such n lie in the hard third dyadic quarter: choose infinitely many e for which 2p^e has dyadic logarithmic phase strictly inside (log_2(3/2),log_2(7/4)), bounded away from the endpoints (log_2 p irrational). Round sqrt(2p^e) upward to the nearest odd s congruent to 2 mod r; the relative error tends to zero, preserving both the band and hard-quarter inequalities.

Explicit hard-quarter certificates (n,p,r,e):
    49,19,9,1
    841,19,9,2
    212521,87211,27,1
    27600838225,117371,121,2
    51549432025,135433,81,2
    6469789225,1459,243,3
These use nonsquarefree exact orders and thus are outside the squarefree-order candidate constructions. They are not claims of new finite coverage over the existing sieve PRs. The n=49 example closes the specific coverage gap mentioned in #186/#188 for those restricted routes.

## 4. Limits and handoff

The prime-power subroute is still not pointwise sufficient. For example n=115²=13225 is in the hard quarter, and n-4=3²*13*113, so the only eligible order in section 3 is r=9. B_9=57=3*19 and its primitive part is 19. Neither 19²=361 nor 19³=6859 (nor any other power) is in (n/3,n/2]. This is not a counterexample to the target. The general sign algorithm in section 2 may select other orders. It does not itself locate a negative-character prime factor of B_r/E_r in the needed band. The remaining pointwise problem is to select r with a guaranteed admissible negative-character primitive divisor for arbitrary remaining square n, or a different global argument. This note does not prove the nonsquare-degree portion either.

Exact local Python 3.13.5/SymPy 1.14.0 replay: 11,476 direct Jacobi comparisons, 9,173 primitive comparisons, 21 prime-power checks, two 101-digit near-diagonal controls, six explicit hard-quarter witnesses, including two direct Euclidean resultants of the degree-n normalized polynomial. PASS; 1.75 s, 129792 KiB peak RSS. The source is transcribed into the branch; fresh-checkout replay not run. The finite checks corroborate, not prove, the general identities.

Lean, lake, elan absent and git ls-remote failed DNS. Lean/cache/project tests/verifier NOT RUN. First formal goal: prove the integer congruence 2^n C_(2r-n) = C_n mod C_r for odd 0<n<2r, then apply the Jacobi supplementary law, reciprocity, and exact-order correction; formalize the modulo-5 prime-power criterion and connect the #151 band bridge. Next commands from the repository root:
    python3 Yamamura/Research/check_exponent_euclidean_character.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No formal or linked graph promotion, no complete proof or refutation claimed.

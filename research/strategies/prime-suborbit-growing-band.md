# Prime-order suborbit certificates and growing leading bands

Refs #1 (target/exploration), #75 (fixed-band exterior norm), #71/#82 (reciprocal tail bands), #130 (different fixed-multiplier setting). Primary role: mathematical research. Proof candidate; not Lean checked.

## 1. Setup and precise new obstruction

For odd prime p≤n, let q=p^e≤n<pq, m=floor(n/q), H_m=Σ_{j=1}^m X^j/j, G_n=Σ_{j=0}^{n−1}X^j. In Z_(p), qF_n reduces to H_m^q by the coefficient selection k=jq. Thus the normalized resultant Res(G_n,qF_n) vanishes mod p iff G_n,H_m share a root. Suppose n=ell^a for an odd prime ell, p≠ell, and b=ord_ell(p)>1. A common root α has exact order h=ell^j, 1≤j≤a (α≠1 since G_n(1)=n≠0 mod p), and degree d=ord_h(p)≤m−1. Reduction of units modulo ell has ell-power kernel, so d=b ell^t for some t≥0.

For ANY prime r|b, set k=d/r. Then p^k≠1 mod ell because b∤k (r≠ell), and p^(kr)=1 mod h. The geometric identity implies Σ_{i=0}^{r−1}p^(ki)=0 mod h, since p^k−1 is a unit modulo h. Consequently α,α^(p^k),…,α^(p^((r−1)k)) are r distinct roots of H_m/X with product 1. This is stronger than requiring the product of the entire degree-d orbit to equal 1: it detects a prime-order suborbit even when d is composite. More generally the same argument works for any h|n, p∤n with gcd(p^(d/r)−1,h)=1, where d=ord_h(p).

## 2. Smaller integral certificate and explicit growing-band bound

Put s=m−1, L=lcm(1,…,m), P=L H_m/X∈Z[X], A=L/m, and let α_1,…,α_s be its complex roots with multiplicity. For 2≤r≤s define B=binom(s,r), D=binom(s−1,r−1), and

W_(m,r)=A^D ∏_{|I|=r}(1−∏_{i∈I}α_i).

This is an integer. Indeed the symmetric polynomial in the roots has degree at most D in each variable. Any symmetric polynomial over Z of coordinatewise degree ≤D is an integer combination of products of elementary symmetric polynomials with at most D factors: subtract the lexicographic leading monomial λ=(λ_1≥…≥λ_s) using e_1^(λ_1−λ_2)…e_s^λ_s; this product has that leading monomial and coordinatewise degree ≤λ_1≤D. Iterate in the finite set of bounded monomials. Each elementary symmetric value has denominator dividing A. The same polynomial identity is valid mod p>m, with A invertible. Hence the suborbit above forces p|W_(m,r).

All complex roots have modulus >1: writing P=Σ a_j X^j with strictly decreasing positive a_j, multiplication by 1−X gives a_0=Σ_{j=1}^{s}(a_(j−1)−a_j)z^j+a_s z^(s+1) at a root z. For |z|<1 this contradicts the triangle inequality; equality for |z|=1 forces z=1, which is not a root. Thus W≠0. Moreover |1−∏α_i|≤2∏|α_i|, and ∏|α_i|=L/A. Each root occurs D times, so

0<|W_(m,r)|≤2^B L^D≤2^(B+2mD).

For completeness L(m)≤4^m: L(m)/L(ceil(m/2)) divides binom(m,floor(m/2)), since each new prime power in (ceil(m/2),m] contributes one to its prime valuation and there is at most one such power per prime; the other factorial-valuation terms are nonnegative. Induct, using binom(m,floor(m/2))≤2^m for even m, and ≤2^(m−1) for odd m (two equal central coefficients). Base m=1.

Therefore for n=ell^a and r|ord_ell(p), singularity is impossible if r>m−1 or p>2^(binom(m−1,r)+2m binom(m−2,r−1)). In particular the latter exponent is at most (1+2r)m^r/r!, giving a growing band m < (r! log_2(p)/(1+2r))^(1/r). For even b take r=2: exact exponent (m−1)(m−2)/2+2m(m−2). This replaces the fixed-band obstruction by a uniform sqrt(log p) band for all even-order primes, without assumptions on the size of ell or a. For n=ell² the only p≡1 mod ell singularities are linear: m<ell for p≠ell (if p<ell then m<p; otherwise m≤ell²/p<ell), and a root of order ell² has degree ell because p<ell² and p≡1 mod ell. p=ell has m=1 and is nonsingular.

## 3. Even-order refinement: reciprocal resultant and exact first ten bands

When b is even, the r=2 suborbit is an inverse pair. For P*=X^s P(1/X),

Res(P,P*)=(-1)^s P(1)P(−1) W_(m,2)^2.

Indeed expand the resultant as A^(2s)∏_(i,j)(1−α_iα_j), separating diagonal and off-diagonal pairs. This computes the smaller certificate by one degree-s resultant and integer square root rather than the compound determinant. For singularity of prime-power order with even b, p must divide W; the irreducible factor of α is reciprocal since inversion belongs to its orbit. Its degree is even and it divides gcd(P,P*) mod p.

Exact classification m=2,…,10: factor each nonzero W_(m,2) (empty product 1 when s=1), and for every prime p>m dividing it compute the reciprocal gcd. All irreducible factors have degree ≤2. Each relevant irreducible quadratic is monic with constant 1 (norm of the inverse pair). Its order divides p+1; exact exponent stripping gives all nine orders:

|m|p|order|
|--:|--:|--:|
|4|5|6|
|5|11|3|
|5|19|20|
|6|19|5|
|7|17|9|
|8|1827395993|53746941|
|9|1397960226850577147|51776304698169524|
|10|11|3|
|10|11|6|

Only four are odd prime powers: (5,11,3),(6,19,5),(7,17,9),(10,11,3). Thus for arbitrary n=ell^a with even ord_ell(p), m≤10, singularity occurs iff the corresponding (m,p,h) is listed and h|n. In particular all such primes are nonsingular at n=ell²: ell=3 gives n=9<p in its three triples, ell=5 gives n=25 at p=19 in band 1. The first three exceptions were already covered by #75; the new classification covers even order in bands 8–10, and the quantitative prime-suborbit bound is independent of this finite computation. The odd-order case is not claimed covered by this finite table.

## 4. Verification / remaining obligation

Replay: python3 Yamamura/Research/check_prime_suborbit.py (Python 3.13.5, SymPy 1.14.0). Exact run passed in 1.50s, peak RSS 130188 KiB: 20 candidate (m,p) pairs, 9 quadratic orders, 55 recursively Lucas-certified primes, 976 independent finite-field power/gcd controls for odd primes ell<500 and p<150, even ord_ell(p), m≤10. SymPy factorization is used for discovery; every integer factorization is multiplied back and every prime recursively certified via the complete p−1 factorization and Lucas gcd criterion. Quadratic irreducibility, gcd factor reconstruction and exact order tests are checked. The bounded controls are not the universal proof.

Lean/lake/elan unavailable; Lean/cache/unit tests/verifier NOT RUN. First formal obligation: prove the prime-order suborbit product identity in a finite field using geometric sum and the unit p^k−1 modulo ell^j. Then formalize the symmetric polynomial denominator bound, root modulus bound and integer resultant identity; certify the finite table. Next commands: python3 Yamamura/Research/check_prime_suborbit.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

The remaining central obstruction is selecting, for EACH odd square n, a prime whose normalized resultant is a nonresidue (or a prime of odd discriminant valuation). The new lemma removes singularity for a growing range of even-order primes, not the character-sign obstruction. It does not settle Yamamura or claim a complete route. No graph/target/active-route changes.

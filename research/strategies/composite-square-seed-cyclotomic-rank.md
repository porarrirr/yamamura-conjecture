# Mixed-prime square seeds: cyclotomic square-root gap and near-full character rank

Refs #1 (target, exploration), #2/#49/#63/#89. Primary role: mathematical research. Candidate only; no selected route or target change.

## Statements

1. For every odd squarefree integer r>1 and integer k>=r, Phi_(2r)(2^k) is not a square in Z. In particular, for every odd s>1, V_s=Phi_(2s^2)(2) is nonsquare (use r=rad(s), k=s^2/r>=r). The single-prime case agrees with #89; the mixed-prime case is the new delta.
2. Unless there exists a prime p dividing s with p=1 mod 8 and ord_p(2)=2(s/p^v_p(s))^2, V_s has a prime divisor l of odd valuation with ord_l(2)=2s^2. The exceptional condition is sufficient to make this argument inconclusive, not a counterexample to private odd valuations.
3. Among odd 3<=s<=Y, at most O(Y^(3/5)) satisfy that exceptional condition. Consequently the classes of C_s=(2^(s^2)+1)/3 in Q^*/Q^{*2} have rank at least Y/2-O(Y^(3/5)) for s<=Y. In particular all the nonexceptional C_s are jointly independent (even when their seed prime factors overlap). This extends the independent prime and nested prime-power seeds of #63/#89.
4. Conditional only on the already-derived band-two congruence in #2/#49/#63 (still to be integrated/formalized), for any finite set of J such nonexceptional seeds the relative density of primes witnessing at least one shifted-square tower is exactly 1-2^(-J), outside a finite exceptional set. This supplies many independent witness families, not pointwise coverage of arbitrary degrees.

## 1. Exact square-root gap

Write P(z)=Phi_(2r)(z), d=phi(r)/2, q=min prime divisor of r, M=r/q, and tau=2^omega(r). The product
P(z)=prod_(j|r)(1+z^j)^mu(r/j)
has constant coefficient 1 and linear coefficient mu(r)=+/-1, and P is monic reciprocal of degree 2d. Let f(z)=sqrt(P(z))=sum_(i>=0) a_i z^i be the analytic branch equal to 1 at zero on |z|<1, also defined by the product with exponents mu(r/j)/2.

Put B=d+v_2(d!)=2d-s_2(d) <=2d-1. In the formal expansion sum_(h>=0) binom(1/2,h)(P-1)^h, the contribution with h=i to a_i has v_2=-i-v_2(i!), since the linear coefficient is odd and the binomial numerator consists of odd factors. All h<i terms have strictly larger 2-adic valuation (integer polynomial coefficients; -h-v_2(h!) strictly decreases). Thus a_i is dyadic and has exactly that valuation for i>=1. For any even integer X, the truncated reciprocal square root
S(X)=sum_(i=0)^d a_i X^(d-i)
has exact reduced denominator 2^B, because the constant term a_d has uniquely lowest valuation. Its distance from every integer is at least 2^(-B).

For X=2^k, k>=r, reciprocity gives sqrt(P(X))=X^d f(1/X), with positive real root (P(X)>0).

Mixed-prime case: set rho=1-1/(2q). For |z|=rho each factor of f is bounded in absolute value by (1-rho^j)^(-1/2). For j>1, j>=q and rho^j<=rho^q<=exp(-1/2)<2/3. The j=1 factor is at most sqrt(2q). Therefore the maximum modulus is at most sqrt(2q)*2^(tau-1)<=2^(q/2+tau-1), using 2q<=2^q for q>=3.

Cauchy's coefficient estimate and a geometric series give
|sqrt(P(X))-S(X)| <= 2^(q/2+tau-1) rho^(-(d+1)) / (X(1-1/(rho X))).
Bernoulli gives rho^q>1/2, and d+1<=qM/2. Also rho X>2, so the bound is strictly less than 2^(q/2+tau+M/2-k).
Since phi(r)=(q-1)phi(M)<=(q-1)(M-1), we have r-phi(r)>=M+q-1. Multiplying the strict error bound by 2^B gives an upper bound strictly below 2^(tau-(M+q)/2). This is <=1: if omega=2, M>=q+2 and M+q>=8; if omega>=3, M>=5^(omega-1)>=2^(omega+1)=2tau. Thus the error is strictly smaller than the distance of S from every integer, proving nonsquareness.

Single-prime case: r=q, d=(q-1)/2, f(z)=(1+z^q)^(1/2)(1+z)^(-1/2). Through degree d the coefficients are those of (1+z)^(-1/2). At z=1/X the alternating series has remainder at most X^(-(d+1)), since binomial coefficient magnitudes are <=1 and decrease. The other factor contributes at most (1/2)X^(-q) before multiplication by X^d. Hence error <2/X<=2^(1-q)<2^(-B) as B<=q-2. This proves the same statement.

Finally Phi_(2s^2)(2)=Phi_(2r)(2^(s^2/r)) by the cyclotomic prime-power substitution identity (the indices have the same radical, including 2, and s is odd). Since every exponent of s^2 is at least two, k=s^2/r>=r. No asymptotic hypothesis.

## 2. Private odd prime

For an odd prime p let f=ord_p(2). By LTE,
v_p(2^h-1)=0 if f does not divide h, and v_p(2^f-1)+v_p(h/f) otherwise.
Mobius inversion on 2^h-1=prod_(j|h) Phi_j(2) gives v_p(Phi_N(2))=0 unless N=f or N=f*p^b (b>=1). In the latter case it is exactly 1: on divisors of N/f the constant term cancels, and sum_(j|N/f) mu((N/f)/j) v_p(j) is 1 precisely for positive powers of p. All values here are odd, so p=2 is irrelevant.

For N=2s^2, a nonprimitive prime divisor must be p|s, b=2v_p(s), f=2t^2 where t=s/p^v_p(s). Since f|p-1, p>=2t^2+1>t. Thus p is the unique largest prime factor of s; there can be at most one such prime. If none exists, statement 1 directly forces a primitive odd valuation. If it exists and p!=1 mod 8, the remaining primitive factor V_s/p is p mod 8, because V_s=1 mod 8 by the substitution in section 1 with k>=r>=3. An odd square is 1 mod 8. So again a primitive prime occurs to odd valuation.

A genuine exceptional *condition* is s=1218897=9*135433: p=135433 is prime, p=1 mod 8 and ord_p(2)=162. The script checks exact order and primality. It does not compute V_s or claim the private-prime statement fails at this s.

## 3. Quantitative rank

Count exceptional s<=Y written as t p^a, a>=1, t odd and coprime to p, ord_p(2)=2t^2, p=1 mod 8. t=1 is impossible: ord_p(2)=2 implies p=3. Thus t>=3. For fixed t, p divides 2^(t^2)+1 and p=1 mod 2t^2. At most t^2+1 different primes divide that integer (bound via product of distinct primes). For a=1 there are at most Y/(2t^3) positive progression indices p=1+2t^2 j with p<=Y/t. Split at T=floor(Y^(1/5)): sum_(t<=T)(t^2+1)=O(T^3) and sum_(t>T)Y/(2t^3)=O(Y/T^2). Total O(Y^(3/5)).
For a>=2, p<=sqrt(Y/t), so the number of positive progression indices is at most sqrt(Y)/(2t^(5/2)). There are at most log_2(Y) possible a. Summing over t>=3 yields O(sqrt(Y) log Y)=O(Y^(3/5)). This counts a superset of exceptions; no prime distribution theorem is needed.

For each nonexceptional seed s, choose a private odd-valuation l as above. It satisfies l>=2s^2+1>3 and divides C_s to odd valuation. For every positive u<s, l cannot divide 2^(u^2)+1, since that would imply 2s^2|2u^2. Therefore l divides no earlier C_u. In any finite nonempty subset of nonexceptional seeds, the largest seed's private prime witnesses the nonsquareness of their product. This is triangular squareclass independence, not pairwise coprimality. The count of odd seeds gives rank >=Y/2-O(Y^(3/5)).

## 4. Transfer to existing second-band method and its limit

For odd seed s>=3 and prime ell>=5 with ell not dividing 2s-3, put
n_j=( (3 ell^(2j)+2s-3)/2 )^2.
The root is odd, n_j is a square, ell does not divide n_j, and n_j=s^2 mod ell-1. For sufficiently large j, 2ell^(4j)<=n_j<3ell^(4j), hence the band-two formula in #2/#49/#63 gives the discriminant squareclass character (C_s/ell), provided ell does not divide C_s. Thus a negative character certifies all sufficiently large j. Independent squareclasses yield exactly 2^(-J) relative prime density for each specified length-J character vector (quadratic reciprocity + PNT in reduced AP, or multiquadratic Chebotarev). For a finite collection, remove the finite set of bad primes for all transfers. The union density is 1-2^(-J).

Important limitation: the private prime l itself exceeds 2s^2 and does not supply a second-band prime for the prescribed degree s^2. A character-density assertion at fixed seed gives no guarantee that the short, degree-dependent admissible prime intervals contain a negative character for every prescribed s. This is the first unresolved mathematical obligation. Also, the excluded case p=1 mod 8 may still have a primitive odd valuation; to remove it, prove V_s/p nonsquare (current square-root argument treats V_s, not V_s/p).

## Verification and handoff

Standalone exact Python 3.13.5 / SymPy 1.14.0 check:
`python3 Yamamura/Research/check_composite_square_seed_rank.py`
75 exact square-root gap checks for odd s=3..151, 33 further mixed-radical checks at k=r+1, 75 triangular rank rows and 2775 integer gcd comparisons, and the genuine exceptional condition above. The actual inequalities are checked using rational squared endpoints, no floating arithmetic or huge-value factorization. Local replay 1.42 s, 128520 KiB peak RSS. Initial implementation used float division at the first coefficient; corrected to Fraction and reran successfully.

Lean/lake/elan unavailable and git ls-remote failed DNS in the execution container. Lean/cache/standard tests/verify.py NOT RUN; no formal or linked claim. First formal goal: for P in Z[X] with constant 1 and odd linear coefficient, prove the exact 2-adic denominator of the formal square-root coefficients, then reciprocity, Cauchy bound and LTE support. Next commands:
```
python3 Yamamura/Research/check_composite_square_seed_rank.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
Target, graph and active route unchanged. No complete proof/refutation.

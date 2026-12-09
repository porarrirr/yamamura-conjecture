# Natural density of multiple second-band witnesses along polynomial degrees

Status: mathematical research candidate, exploration, target node, refs #1, #2, #48, #49, #50, #55. No target, graph, or route change. Lean and standard repository harness not run. Unlike #48/#50/#55 (logarithmic density), this gives ordinary relative natural density, including prime parameters. Unlike #49, the degree need not be a square, and the number of witnesses can be any prescribed fixed integer. We independently give the prime selection argument and use a two-character moment instead of an exponentially large pattern expansion.

## Claim

Let f in Z[T] have degree d>=1 and positive leading coefficient. Fix h>=1 and a residue a modulo h such that f(t)=1 mod 4 whenever t=a mod h (or refine the progression modulo lcm(h,4)). For any fixed J>=1, the set of positive t=a mod h for which there are fewer than J distinct primes p>=5 with p not dividing f(t), 2p^e<=f(t)<3p^e for some e>=1, and disc(F_{f(t)}) a nonzero p-adic nonsquare has relative natural density zero. If gcd(a,h)=1, the same holds relative to prime t=a mod h. No GRH or Artin assumption. This does not rule out infinitely many exceptions of zero density.

## 1. Exact local criterion

For n=1 mod 4, p>=5, p not dividing n and 2p^e<=n<3p^e, put A=p^e F_n, G=(X^n-1)/(X-1). Then A is p-integral and reduces to X^{p^e}(1+X^{p^e}/2). The roots of G modulo p are distinct and the p^e-power map permutes them. Their product is 1. Thus

    Res(G,A) = (2^n+1)/(3*2^{n-1}) mod p.

Since F_n'=G and the leading coefficient of F_n is 1/n, disc(F_n)=n p^{-e(n-1)} Res(G,A). The sign is positive in this identity since n=1 mod 4 (this assertion concerns the sign factor, not a separate proof of positivity). For nonzero reduction, its square character is chi_p(3n(2^n+1)). Hence a value -1 gives a witness. The character of n cannot be dropped for general f.

## 2. Private-prime selection (fixed parameters)

Fix K>=2, distinct odd auxiliary primes ell_i>=11, none dividing h or the leading coefficient of f, and R=product ell_i^2. For each i fix a reduced class A_i mod R by p=1+ell_i mod ell_i^2 and p=2 mod ell_j^2 for j!=i. Fix any c with 1/2<c<1. For every sufficiently large real X there exist primes p_i in [cX,X], in their respective classes, with ell_i dividing ord_{p_i}(2) and Q_i=P^+(p_i-1)>X^{0.55} dividing ord_{p_i}(2).

Proof: write C=(1-c)/phi(R). The weighted sum of log(p-1) in the class in [cX,X] is (C+o(1))X by fixed-modulus PNT. Expand log(p-1) as sum log q over prime powers q^j dividing p-1. Powers of primes dividing R contribute o(X) since the prescribed valuations are at most one. For q^j<=X^.49, q coprime to R, apply Bombieri--Vinogradov at the moduli Rq^j and subtract the two endpoints; the main term is (.49 C+o(1))X, since sum_{q^j<=z} log q / phi(q^j)=log z+O(1). The error after weighting by log q is o(X) by choosing a sufficiently large log-saving exponent. These moduli are distinct. Higher powers q^j>X^.49, j>=2, contribute O(X^(.755) log^2 X): count all integers 1 mod q^j by X/q^j, split q at X^.245, and bound the geometric tails. For X^.49<q<=X^.55, apply the interval Brun--Titchmarsh bound to the unique reduced CRT class mod Rq; the total is at most

    (2 log(.51/.45) C+o(1)) X.

This follows from partial summation and Mertens' prime sum, with denominator log((1-c)X/(Rq)). Thus at least (.25 C+o(1))X weighted mass comes from p with a prime factor of p-1 greater than X^.55, implying at least (.25 C+o(1))X/log X such primes.

The fixed Galois extension L=Q(zeta_R,2^(1/ell_i)) has degree ell_i phi(R): the cyclotomic field is abelian, and X^ell_i-2 is irreducible by Eisenstein; its real root generates a non-Galois extension, so it is not in the cyclotomic field. Kummer theory over the cyclotomic field gives degree ell_i. The Frobenius in the class A_i fixes zeta_ell_i. Of the ell_i lifts exactly one fixes 2^(1/ell_i); this condition is conjugacy invariant since it then fixes all roots of X^ell_i-2. By Chebotarev the number in that class for which 2 is an ell_i-th power mod p is (C/ell_i+o(1))X/log X. Remove them. Finally remove primes with order of 2 at most X^.45; they divide the product of 2^j-1 for j<=X^.45, so their number is O(X^.90)=o(X/log X). For any remaining prime, Q_i divides the order, since otherwise the order divides (p_i-1)/Q_i<X^.45 (Q_i^2>p_i). This proves selection. The p_i are distinct by the classes. This is the fixed-class Goldfeld argument, not an assertion of uniform Chebotarev for growing K or ell_i.

References for standard analytic ingredients: Goldfeld, *On the number of primes p for which p+a has a large prime factor*, Mathematika 16 (1969), 23--27, https://doi.org/10.1112/S0025579300004575; Montgomery--Vaughan interval Brun--Titchmarsh; Bombieri--Vinogradov; Chebotarev; Weil multiplicative character bound (e.g. Iwaniec--Kowalski, Analytic Number Theory).

## 3. Two-sided sign lemma (new ingredient)

For one selected prime p write ord_p(2)=ell Q b with pairwise coprime factors (ell and Q occur once). Choose g and z of respective orders ell,Q by CRT idempotent exponents of 2. Fix the residue of t mod b; then

    2^{f(t)}=u z^{f(t) mod Q} g^{f(t) mod ell}

for a fixed u in F_p^*. Let H=<z>. For either T=F_ell or T=F_ell^*, write L=|T|. Assume f is of degree d modulo ell and Q (eventually true for Q). For c in uH define

    S(c) = (1/L) sum_{v in T} chi_p(3(1+c g^{f(v)})),
    Z(c) = (1/L) #{v in T: 1+c g^{f(v)}=0}.

Each fiber of f modulo ell has size at most d, hence Z<=d/L, and at most dL ordered pairs (v,w) have f(v)=f(w) modulo ell. For other pairs, their two linear polynomials in c have distinct nonzero roots. The subgroup average of their product character has absolute value <= (2 sqrt(p)+1)/Q: use character orthogonality on F_p^*/H to express the coset sum as the average of complete mixed multiplicative character sums over F_p^*. Write the twisting character and quadratic character as powers of a primitive multiplicative character. The resulting polynomial has at most three distinct roots (0 and the two distinct nonzero roots), with exponents at the two nonzero roots equal to (p-1)/2. It is not a (p-1)-st power. Weil gives 2 sqrt(p), allowing 1 for exclusion of zero. The diagonal terms are bounded by 1. Consequently

    E_{c uniform in uH} S(c)^2 <= d/L + (2 sqrt(p)+1)/Q.

As t mod Q varies uniformly over all residues or nonzero residues, the map t -> u z^{f(t)} has fibers at most d. The distribution is dominated by 2d times uniform on uH (since Q/(Q-1)<=2). By Markov, the probability that |S|>1/4 is at most

    32d (d/L + (2 sqrt(p)+1)/Q).

If L>=4d and |S|<=1/4, both positive and negative characters occur on at least L/4 of T: their fractions are (1-Z+S)/2 and (1-Z-S)/2. This is why the argument also handles the unknown independent factor chi_p(f(t)). In contrast, an all-positive-pattern bound alone would not prove the general polynomial case.

## 4. CRT, degree bands, and ordinary counting

Fix eta>0 and J. Choose K>=max(J,2) so binom(K,J-1)(3/4)^{K-J+1}<eta. Then choose K distinct private primes ell_i (none dividing h or leading coefficient), all large enough that ell_i-1>=4d and sum_i 32d^2/(ell_i-1)<eta. All these choices are fixed as the parameter tends to infinity.

For a large real Y let n0=f(Y)>0, e=4dK, X=(n0/2)^{1/e}, c=(.37/.5)^{1/e}>1/2. Choose a fixed lambda>1 with lambda^d<1.10. For sufficiently large Y, f is increasing and f(Y)<=f(t)<1.11 f(Y) on [Y,lambda Y]. Every selected p_i satisfies .37 f(Y)<=p_i^e<=.5 f(Y), so 2p_i^e<=f(t)<3p_i^e on the entire interval.

Write o_i=ord_{p_i}(2)=ell_i Q_i b_i, Mpriv=product ell_i, M0=lcm(h, p_1,...,p_K, Q_1 b_1,...,Q_K b_K), M=M0 Mpriv. Then gcd(M0,Mpriv)=1. Indeed the ell_i were chosen not to divide h, and the classes ensure ell_i does not divide p_j-1 for j!=i and occurs just once in p_i-1. All p_i eventually exceed the ell_j and h. Further p_i never divides p_j-1: p_j-1<2p_i since c>1/2, and p_j-1 is even whereas p_i is odd. In particular each p_i is independent of the order factors, and Q_i is coprime to h,b_i and to all p_j. Q_i may occur in another order factor; this is harmless because only its marginal distribution, not joint independence of Q_i, is used. Finally

    M <= h product_i p_i(p_i-1) <= h X^{2K}=O_f,h(Y^{1/2}).

Consider either all residues t mod M with t=a mod h, or only reduced residues mod M satisfying that condition (assuming gcd(a,h)=1). In both cases CRT makes the private ell_i residues independent uniform on T_i=F_ell_i or F_ell_i^*. For the M0 component, condition only on the residue mod b_i and mod h; Q_i is uniform on F_Q_i or F_Q_i^*. By the sign lemma and a union bound, the proportion of M0 residues for which any prime fails the two-sided sign lemma is <=eta+o(1), since sqrt(p_i)/Q_i=O(X^(-.05)). In addition discard M0 residues with f(t)=0 mod any p_i, of fraction O_d,K(1/X), by the root bound and the independence of p_i from h. For all remaining M0 residues the sign of chi_{p_i}(f(t)) is fixed and nonzero. At least 1/4 of the private t mod ell_i give the opposite sign of chi_{p_i}(3(1+2^{f(t)})), hence a local nonsquare witness. Conditional on M0 these successes are independent since each depends only on its own private coordinate. The fraction with fewer than J successes is at most binom(K,J-1)(3/4)^{K-J+1}, by a union bound over subsets of K-J+1 failures. Overall at most 2eta+o(1) of the eligible residue classes are exceptional, in either model.

For integer t, each class mod M occurs (lambda-1)Y/M+O(1) times in the block. Because M=O(Y^1/2)=o(Y), the relative fraction of bad integer parameters is <=2eta+o(1).

For prime t in a reduced progression, primes in this block eventually exceed M and hence are units mod M. For each reduced class mod M the interval Brun--Titchmarsh bound gives at most

    2(lambda-1)Y / (phi(M) log((lambda-1)Y/M))

primes. There are phi(M)/phi(h) eligible reduced classes. PNT in the fixed progression gives (1+o(1))(lambda-1)Y/(phi(h)log Y) total primes in the block. The bad fraction is therefore at most (4+o(1))(2eta+o(1)), since log((lambda-1)Y/M)>=.5 log Y+O(1). No uniform PNT or BV at the particular variable modulus M is being assumed. This reduced-class step is essential; bounds for all residues alone do not control prime parameters.

For any fixed eta the estimate holds for all sufficiently large Y, uniformly over blocks [Y,lambda Y]. Partition [1,T] into descending geometric blocks with upper endpoints T, T/lambda, ...; the bounded initial range is negligible. Let eta tend to zero. This proves the claim, with J arbitrary.

## 5. Verification and limitations

Finite replay: python3 Yamamura/Research/polynomial_natural_density.py. Python 3.13.5, SymPy 1.14.0; 1500 subgroup tables (both full and reduced private residues), 7000 exact CRT exponent decompositions, 21659 cells where the two-sided implication was tested, 40 independent uncompressed modular resultants (16 negative, 21 positive, 3 zero); 2.91 s, 129600 KiB peak RSS. The script checks a rational relaxation of the moment bound with ceil sqrt(p), not the analytic theorems or the conjecture. The local resultant tests include nonsquare degrees, with the n factor retained.

No Lean/lake/elan executable; git ls-remote failed DNS. Lean, cache, standard unit tests and verifier NOT RUN. The elementary final sign-count inequality is kernel-compiled in `Yamamura.Research.PolynomialNaturalDensity`. First remaining formal goal: p-integral polynomial reduction and resultant formula (cf. #2/#54), then finite-field character orthogonality and Weil, prime selection using BV/BT/Chebotarev, and growing-modulus CRT counting. Next commands: lake exe cache get; lake env lean Yamamura/Research/PolynomialNaturalDensity.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

The full pointwise conjecture remains open. In this proof K and ell_i depend on eta and are fixed before Y grows; no effective growing-parameter Chebotarev or zero-exception estimate is claimed. Even arbitrarily many witnesses for almost every parameter cannot rule out a single exceptional n. The remaining pointwise obstacle is to force a negative character for each individual n (or develop a global discriminant nonsquareness argument); fixed-prime local-square blocks in #23/#52/#55 rule out shortcuts via a fixed finite set. No claim of disproving the target.

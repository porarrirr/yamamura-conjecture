# Unconditional quantitative square-degree sieve (candidate)

Refs #1 (target/exploration), #49, #59, #61, #68. Primary role: mathematical research; negative-count and period-budget arithmetic are Lean verified, while analytic/moment arguments are not. This strengthens the fixed-parameter natural-density argument and explicitly controls growing fields and higher moments. It neither proves pointwise coverage nor claims the conditional GRH rate in #49. Target, Result, proof graph and active route unchanged.

**Claim.** There exist absolute c,C>0 and Y0 such that for Y>=Y0, the number of odd integers 3<=s<=Y for which disc(F_(s²)) is a rational square is at most

    C Y exp(-c loglog Y / logloglog Y).

No GRH or Artin conjecture is used. The same bound holds for roots failing to have any nonsingular second-band witness (the stronger auxiliary claim). The constants and threshold are not numerical. Use natural logarithms and sufficiently large variables throughout.

## 1. Local criterion

For n=s² odd, p>=5, e>=1, p∤s, and 2p^e<=n<3p^e, put G_n=1+X+...+X^(n-1). The derivative is G_n, and D_n=disc(F_n)=n Res(G_n,F_n). In Z_(p)[X], p^e F_n reduces to X^(p^e)(1+X^(p^e)/2). The nonidentity nth roots over an algebraic closure of F_p are distinct (p∤n); raising to p^e permutes them, and their product is 1. Thus

    Res(G_n,p^e F_n) = (2^n+1)/(3*2^(n-1)) mod p.

Since n and p^(e(n-1)) are squares, chi_p(3(1+2^n))=-1 suffices for D_n to be a nonsquare in Q_p. A zero character is inconclusive. This is the second-band identity shared with #49.

## 2. Growing parameters and uniform prime selection

Fix a large root-window left endpoint T, with roots in [T,1.05T]. Set
    U=loglog T, K=floor(U/(1000 log U)), e=16K,
    P=(T²/2)^(1/e), alpha=(0.8)^(1/e).
Choose K distinct primes r_i in [K²,2K²] (PNT ensures existence for large K), let L=product r_i, m=L². Choose reduced classes a_i modulo m by a_i=1+r_i mod r_i² and a_i=2 mod r_j² for all j!=i. All choices depend on T, not on a particular root s. Every p in [alpha P,P] satisfies 2p^e<=s²<3p^e throughout the window.

Uniformity budget: log m<=2K log(2K²)<=5K log K<=0.005 U for sufficiently large T. Also log P=(2 log T-log 2)/(16K), so loglog P=U-O(log U). In particular m<=(log P)^0.01, r_i<=(log P)^0.01, and K=(log P)^o(1). The interval length H=(1-alpha)P is asymptotic to (-log 0.8)P/e, hence H=P/(log P)^o(1). Let W=H/phi(m).

We show uniformly for all i that there exists a prime p_i in [alpha P,P], p_i=a_i mod m, for which both r_i and some prime Q_i>P^0.55 divide ord_(p_i)(2). The r_i occurs to exponent one in p_i-1 and every other r_j is absent. The Q_i also occurs to exponent one, is distinct from all r_j, and need not be private.

**Large factor of p-1.** Uniform Siegel-Walfisz at the two endpoints gives a prime count (1+o(1))W/log P and sum of log(p-1) equal to (1+o(1))W. Split the latter via log(p-1)=sum_(q^j | p-1) log q. Primes dividing m contribute o(W) since their valuations are exactly fixed by the chosen class. For q^j<=P^0.49 and gcd(q,m)=1 the CRT modulus m q^j<=P^0.495 for large P. Bombieri-Vinogradov at both endpoints, with a fixed sufficiently large logarithmic saving, gives a total error O(P/(log P)^A) after absorbing the log q weights (the map q^j -> m q^j is injective). This is o(W). The main term is
    (W/log P) sum_(q^j<=P^0.49, q∤m) log q/phi(q^j)
    = (0.49+o(1))W.
Here prime-power Mertens gives log z+O(1) up to z; removing q|m costs O(log m)=o(log P), and replacing log p by log P in the window causes relative o(1) error.

Prime powers q^j>P^0.49 with j>=2 contribute O(P^0.755 log² P + P^0.5 log² P)=o(W), even without restricting to primes or the progression: count multiples by P/q^j+1; for q<=P^0.245 sum the geometric tail above P^0.49, and for larger q bound by the tail j>=2. For P^0.49<q<=P^0.55 use interval Brun-Titchmarsh with modulus mq (gcd(q,m)=1). The contribution is at most
    sum_q 2H log q / [phi(m)(q-1) log(H/(mq))]
    = (2 log(0.51/0.45)+o(1))W.
The last equality is the usual partial summation with the prime Mertens estimate, since log(H/m)=log P+O(loglog P), uniformly. As 2 log(0.51/0.45)<0.251, the remaining log weight is greater than 0.25W for large P. There are therefore at least 0.25W/log P primes in the class with a prime divisor Q>P^0.55 of p-1.

**Uniform exclusion of r-th powers, including exceptional zeros.** Let E_i=Q(zeta_m,2^(1/r_i)). It is Galois over Q; over the cyclotomic field the radical has degree r_i because the cyclotomic field is unramified at 2 (m odd) and X^r_i-2 is Eisenstein at every prime above 2. Thus N_i=[E_i:Q]=r_i phi(m). The relative discriminant divides the polynomial discriminant ideal (r_i^r_i 2^(r_i-1)), and the cyclotomic discriminant has absolute value at most m^phi(m). The tower formula yields
    log |disc(E_i)| <= N_i log(2mr_i).
In particular N_i<=(log P)^0.02 and log |disc(E_i)|<=(log P)^0.03 for large T.

Use the absolute uniform effective Chebotarev estimate (1.2) in Thorner-Zaman, A unified and improved Chebotarev density theorem, arXiv:1803.02823v3, p.1, attributed there to V.K. Murty. Its range log x >> (log D_E)^2/N_i + N_i(log N_i)^2 holds at both endpoints by the preceding bounds. The error for one conjugacy class inside the factor |C|/N_i is O(x exp(-c0 sqrt(log x/N_i))). This is o(H/log P) uniformly. The possible exceptional term is -theta Li(x^beta), theta in {-1,0,1}, with the same beta and theta at both endpoints. For 0<beta<1, the derivative of Li(x^beta) is x^(beta-1)/log x, bounded above by 1/log x; hence the difference across the window contributes at most one additional main term in absolute value. No lower bound on 1-beta is needed.

For p=a_i mod m, r_i | p-1. The condition 2^((p-1)/r_i)=1 mod p is equivalent to the Frobenius fixing the radical (since the roots of unity of order r_i are fixed). There is exactly one lift of a_i fixing it; this element is central because it fixes all conjugate radicals, and the cyclotomic quotient is abelian. Thus the bad primes are counted by a singleton conjugacy class, and the effective estimate gives at most
    (2+o(1)) H/(r_i phi(m) log P).
This is o(W/log P) because r_i grows. The exceptional zero is not silently discarded; its possible doubling is harmless for this upper bound.

If Q>P^0.55 does not divide ord_p(2), the order is at most P^0.45. The number of such primes is O(P^0.90), since all divide the product of 2^j-1 for j<=P^0.45 and its logarithm is O(P^0.90). This is o(W/log P). Removing these and the r-th power primes leaves a positive count in every class, uniformly. The selected p_i are distinct by their CRT classes. This step is the growing-parameter extension of #49/#59: fixed-field Chebotarev alone would not justify it.

## 3. Growing even-moment lemma

Write ord_p(2)=r Q b for a selected prime; r,Q,b are pairwise coprime, r,Q odd primes. Let g,h be generators of the order-r and order-Q components. Let V be the distinct squares mod r, J=|V|=(r+1)/2, H_Q=<h>. For a coset uH_Q in F_p^*, put
    S(c)=sum_(v in V) chi_p(3(1+c g^v)).
For any positive integer k, expand S(c)^(2k). The number of ordered 2k-tuples of exponent indices in which every index occurs an even number of times is at most (2k-1)!! J^k <= (2k)^k J^k: each such tuple can be partitioned into k pairs of identical indices; choose a pairing, then a label per pair. The contribution of each tuple to the coset average is <=1.

Every other tuple has an odd multiplicity at some distinct nonzero linear root. Remove even powers from its product, correcting at no more than 2k roots where the original was zero. Use orthogonality of multiplicative characters trivial on H_Q to write the sum over c=u x, x in H_Q, as an average of sums over F_p^* twisted by a multiplicative character eta(x). Express eta and the quadratic character as powers of a common generator of the multiplicative character group. At a nonzero root of odd multiplicity the exponent is (p-1)/2 mod (p-1), hence the twisted polynomial is not a full (p-1)-th power. The Weil multiplicative-character estimate applies with at most 2k+1 distinct roots including zero; the correction at removed roots and omission of zero are absorbed by (4k+2)(sqrt(p)+1). Thus the absolute value of each odd-tuple coset sum is at most this last bound, uniformly in k, u, p. The factors of 3 cancel since 2k is even. Consequently
    (1/Q) sum_(c in uH_Q) S(c)^(2k)
       <= (2k)^k J^k + J^(2k) (4k+2)(sqrt(p)+1)/Q.
Markov at |S|>J/2 gives
    bad fraction <= (8k/J)^k + 4^k(4k+2)(sqrt(p)+1)/Q.      (A)

Take k=floor(J/32), valid for J>=64, so k>=J/64 and 8k/J<=1/4. Since r in [K²,2K²], the right side of (A) is O(exp(-c1 K²)+exp(O(K²))P^(-0.05)), uniformly. Outside the bad set, at most one summand is zero (the g^v are distinct); hence at least J/4-1/2>=J/8 of the exponent indices give a negative character. Pulling back through t -> t² mod r gives at least J/8 residues, hence at least 1/16 of all residues t mod r, with a negative character. This is stronger than obtaining just one successful residue, and the higher moment permits r polynomial rather than exponential in K.

## 4. CRT and exceptional root count

For each selected prime write o_i=ord_(p_i)(2)=r_i Q_i b_i. Put M0=lcm(2, o_1/r_1,...,o_K/r_K), M=M0 L. Each private r_i appears only in o_i and to exponent one, so gcd(M0,L)=1. In particular M<=2 product o_i<=2 P^K. Uniform odd residues modulo M can be sampled by first choosing an odd baseline modulo M0, then choosing independent residues t_i modulo r_i.

CRT in the exponent gives 2^(s²)=u_i h_i^(s² mod Q_i) g_i^(t_i²) mod p_i, with generators chosen to incorporate the CRT multipliers and u_i depending only on s mod b_i. Conditional on s mod lcm(2,b_i), the baseline residue modulo Q_i is uniform since Q_i is odd and coprime to b_i. Its square map has fibers of size at most two. Thus the fraction of baselines giving a bad c for i is at most twice (A). The Q_i may be shared across i; only a union bound is used, not independence of these coordinates. By summing, the fraction of bad baselines is
    O(K exp(-c1 K²)+K exp(O(K²))P^(-0.05)).
On every remaining baseline, each private t_i has at least 1/16 probability of a negative character, independently. The fraction failing all selected tests is at most (15/16)^K plus the bad-baseline bound.

The period satisfies M<=2P^K<=2T^(1/8), since 2P^e=T² and e=16K. Passing from residue fractions to actual roots in the window costs O(M) in absolute counts, including parity. Remove roots divisible by a selected p_i: O(K(T/P+1)) such roots. All remaining negative characters are genuine local nonsquare witnesses by section 1. Altogether the number of roots failing all nonsingular band-2 witnesses in [T,1.05T] is
    O(T[(15/16)^K+K exp(-c1 K²)+K exp(O(K²))P^(-0.05)+K/P] + M+K)
    = O(T exp(-c2 K)).
Since K is comparable to loglog T/logloglog T for sufficiently large T, this is the claimed rate on the window. Sum geometric windows up to Y, handling roots below sqrt(Y) trivially; on the remaining windows loglog T/logloglog T is uniformly comparable to loglog Y/logloglog Y and the sum of their lengths is O(Y). This proves the stated candidate. In degree variable X the bound is O(sqrt(X) exp(-c3 loglog X/logloglog X)) for odd square degrees. The cited literature's alternating containment then gives the corresponding count of possible exceptions to Yamamura on this subfamily.

## 5. Independent controls, limitations and next goal

Replay:
    node Yamamura/Research/quantitative_square_density.js
    node Yamamura/Research/quantitative_square_density_nonvacuous.js

The first exact V8 run: 24 prime/order pairs, 216 moment tables (orders 2,4,6), 11694 coset points, 9830 good-coset sign-pullback checks, 15 exhaustive tuple-pairing checks. All passed; these 216 numerical tail bounds are vacuous at the small tested primes. A separate complete coset at p=24806759, r=31, Q=400109, ord_p(2)=rQ, J=16 gives 8439 bad coset elements out of 400109, actual fraction 0.02109175 versus the rigorous numerical upper bound 0.79883857 (h=1). That test is nonvacuous; the code checks primality and exact orders and builds a full Legendre table via integer squares. All JS modular products stay below 2^53. The tests are finite checks, not verification of the analytic theorems or of the final target.

Classical external inputs: Siegel-Walfisz, Bombieri-Vinogradov, interval Brun-Titchmarsh, prime Mertens estimates; for the uniform effective Chebotarev range and error use https://arxiv.org/pdf/1803.02823 equation (1.2); for the character-sum bound use Iwaniec-Kowalski, Analytic Number Theory, Theorem 11.23 (multiplicative-character Weil bound). The second-band discriminant identity ultimately uses Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf.

Lean 4.36.0/lake/elan absent; git ls-remote fails DNS. Lean/cache/unit tests/standard verifier NOT RUN. `QuantitativeSquareDensity.lean` kernel-checks the elementary negative-count and parameter-budget steps, not the analytic theorem. First substantive remaining formal obligation: exact combinatorial pairing bound and the coset character orthogonality identity; then Weil and the uniform analytic estimates. Next:
    lake exe cache get
    lake env lean Yamamura/Research/QuantitativeSquareDensity.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The exceptional count still diverges with Y; this does not imply a pointwise witness. Increasing K beyond this polylogarithmic field/modulus budget requires stronger uniform prime selection, and even an exponential saving in K with K bounded by the period constraint cannot by itself force zero exceptions. The next mathematical obligation is a pointwise construction or global obstruction rather than treating this density estimate as completion. No formal or linked graph claim.
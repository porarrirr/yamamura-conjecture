# Stretched-exponential exceptional-set bound via individual APs and private orders

Role: mathematical research; target/exploration, #1. Complements #49, #78, #173, #151. No target, route, or graph change. This is an unconditional analytic proof candidate, not a kernel-verified theorem. New delta: eliminate the product of all auxiliary primes from the analytic prime-selection modulus by using a union of Brun–Titchmarsh exclusions. This permits a power of log Y, rather than loglog Y/logloglog Y, private primes. The local two-shift second moment is uniform in the common cofactor.

## Claim

For every fixed real 0<a<1/10 there is c_a>0 such that the number of odd positive integers s<=Y for which D_(s^2)=disc(F_(s^2)) is a rational square is

    O_a(Y exp(-c_a (log Y)^a)).

More strongly this bounds roots lacking any nonsingular second-band witness. Below, no GRH is used. Constants and onset are not numerically effective here; a=1/12 is one concrete choice. The prior #78/#173 bound was O(Y exp(-c loglog Y/logloglog Y)). This is an exceptional-set estimate, not a pointwise proof.

## 1. Uniform local failure probability

Let p>3 be prime, let r,Q be distinct odd primes each dividing ord_p(2) exactly once, and let b=ord_p(2)/(rQ). For fixed residue s modulo b, CRT expresses

    2^(s^2)=u h^(x^2) g^(t^2) mod p,

where u is fixed, h and g have orders Q and r respectively, x=s mod Q, t=s mod r. The actual generators absorb CRT idempotents. Write chi for the quadratic character, including chi(0)=0. Put w_v=#{t mod r:t^2=v}/r for v a square residue, including 0. Then sum w_v=1 and sum w_v^2=(2r-1)/r^2.

For c in u<h>, put A(c)=sum_v w_v chi(3(1+c g^v)). For v!=w, the two linear factors have distinct nonzero roots. Multiplicative-character orthogonality on the subgroup H=<h> and the usual mixed multiplicative Weil bound give

    |sum_(c in uH) chi((1+c g^v)(1+c g^w))| <= 2 sqrt(p)+1.

Indeed expand the coset indicator in characters trivial on H. For each such character eta the complete sum over F_p^* is a character sum with at most the three finite branch points 0 and the two distinct roots; neither root loses its nontrivial quadratic local character. The bound 2 sqrt(p)+1 is sufficient for all eta, including trivial. The diagonal terms are <= Q. Therefore

    E_(c uniform uH) A(c)^2 <= (2r-1)/r^2 + (2 sqrt(p)+1)/Q.

The map x -> h^(x^2) has at most two preimages per image point, so E_x A(u h^(x^2))^2 is at most twice this. A zero of a given factor occurs for at most two x, hence averaged zero proportion <=2/Q. By Cauchy–Schwarz the fraction of (x,t) having chi(3(1+2^(s^2))) in {0,+1} is at most

    rho(p,r,Q) = 1/2 + sqrt(1/r+(sqrt(p)+1/2)/Q) + 1/Q.       (1)

This includes singular primes conservatively; no claim is made about their valuation. When r grows and Q> P^0.55, p<=P, (1) is <=2/3 uniformly for large P. In the second band 2p^e<=s^2<3p^e and p∤s, a negative sign is a nonsquare witness by #49/#151 (also follows from the normalized resultant (2^n+1)/(3*2^(n-1)) mod p). All b residues have the same upper bound.

## 2. Prime selection without a product progression modulus

Use fixed a in (0,1/10), K=floor((log Y)^a), e=4K, P=(Y^2/2)^(1/e), I=[(0.74)^(1/e) P,P]. Write delta=1-(0.74)^(1/e), so delta is asymptotic to a positive constant divided by K. Every p in I is in the second band simultaneously for all s in [Y,1.05Y]. In particular 0.37 Y^2<=p^e<=0.5 Y^2 and 1.1025<1.11. Let r_1,...,r_K be any distinct primes in [100 K log K,200 K log K], available by PNT for large K. All logs natural.

For each i, let m=r_i^2 and a_i=1+r_i modulo m. Define B=delta P/(phi(m) log P). Uniformly in i, there are (1+o(1))B primes in I with p=a_i mod m, by Siegel–Walfisz. We show there are >=0.1B primes with all of:
- p=a_i mod m, hence r_i exactly once in p-1;
- r_i divides ord_p(2);
- Q=P^+(p-1)>P^0.55 and Q divides ord_p(2);
- r_j does not divide p-1 for all j!=i.

Here m is **only r_i^2**, not a product of the r_j^2.

### Large prime factor of p-1 in the single progression

The sum of log(p-1) over this progression in I is (1+o(1)) B log P. The prime powers q^j|p-1 with q=r_i contribute O(B log r_i), since r_i is exact. For other q^j<=P^0.49, CRT and Bombieri–Vinogradov for prime counts, uniformly in endpoint, give total

    (0.49+o(1)) B log P.

Indeed the combined moduli m q^j are distinct and <=P^0.495 for large P; the total weighted absolute error is O_A(P log^(-A) P) for arbitrary fixed A after increasing the BV exponent. This is o(B log P), since delta^(-1) and m are fixed powers of log P. The main term uses sum_(q^j<=z) log q/phi(q^j)=log z+O(1); omit r_i and count I by differences of Li. Prime powers q^j>P^0.49 with j>=2 contribute O(P^0.755 polylog P)=o(B log P), by summing the trivial multiples bound P/q^j+1: split q at P^0.245 and sum the geometric tails; there are O(sqrt(P) log P) such powers. For primes P^0.49<q<=P^0.55 use CRT and interval Brun–Titchmarsh, with modulus mq. The contribution is <=

    (2 log(0.51/0.45)+o(1)) B log P.

This follows by partial summation over q from the prime number theorem, since log(delta P/(m q))=(1-log q/log P+o(1)) log P uniformly. Thus at least (1-0.49-2 log(0.51/0.45)-o(1))B log P > 0.25 B log P comes from prime factors q>P^0.55. Each p has at most one such q and weight <=log P. At least 0.25B primes have Q>P^0.55. If Q is missing from ord_p(2), then ord_p(2)<P^0.45; the number of such p is at most sum_(d<=P^0.45) omega(2^d-1)=O(P^0.9)=o(B).

### Exclude missing r_i via a small Kummer extension

Set L_i=Q(zeta_(r_i^2),2^(1/r_i)). This is Galois of degree D_i=r_i phi(r_i^2). The radical root does not belong to the abelian cyclotomic field: Q(2^(1/r_i)) has odd prime degree and is not Galois (real but its other roots are not real). Since the cyclotomic field contains all r_i-th roots of unity, the Kummer degree is r_i. Its absolute discriminant has log |disc L_i|=O(r_i^3 log r_i): use the tower discriminant formula, cyclotomic discriminant bound and the relative discriminant dividing that of X^r_i-2, whose absolute polynomial discriminant is r_i^r_i 2^(r_i-1).

Within the fixed cyclotomic progression p=a_i mod r_i^2, the condition r_i∤ord_p(2) is exactly 2^((p-1)/r_i)=1 mod p. This requires the Frobenius lift to fix the radical root. Because a_i=1 mod r_i, the lift fixing that root is unique and central (commutes with both the Kummer translations and cyclotomic lifts). Its conjugacy class is a singleton of density 1/D_i.

Use unconditional Lagarias–Odlyzko effective Chebotarev: for log x >= C D_i (log |disc L_i|)^2, the prime count for a conjugacy class is its density times Li(x), plus a possible exceptional-zero term bounded by its density times Li(x^beta), with fixed sign for the class, and an error O(x exp(-c sqrt(log x/D_i))) (polynomial factors in degree/log discriminant do not affect the argument). Reference: Lagarias and Odlyzko, Effective Versions of the Chebotarev Density Theorem (1977), Theorem 1.3; see also Thorner–Zaman, A Chebotarev Variant of the Brun–Titchmarsh Theorem and Bounds for the Lang–Trotter conjectures, IMRN (2018), DOI 10.1093/imrn/rnx031. For a possible exceptional zero use the interval difference, not separate upper bounds at endpoints: d Li(x^beta)/dx=x^(beta-1)/log x<=1/log x. Hence the interval exceptional term is at most the interval main term.

The parameter budget is log P=(log Y)^(1-a+o(1)), D_i=(log Y)^(3a+o(1)), log |disc L_i| <= (log Y)^(3a+o(1)), D_i(log |disc L_i|)^2 <= (log Y)^(9a+o(1)). Because 9a<1-a, effective Chebotarev applies at both endpoints. Its exponential error is o(B) uniformly, even with polynomial factors. Missing-r_i primes thus number at most (2/r_i+o(1))B=o(B). No assumption excluding exceptional zeros or Artin primitive-root conjecture is required.

### Exclude all cross-divisibilities by a union bound

For each j!=i, the joint congruences p=a_i mod r_i^2 and p=1 mod r_j specify one reduced class modulo r_i^2 r_j. Interval Brun–Titchmarsh gives at most

    2 delta P / (phi(r_i^2)(r_j-1) log(delta P/(r_i^2 r_j)))
      <= (2+o(1)) B/(r_j-1).

The sum over j!=i is O(B K/(K log K))=o(B). Thus all cross-divisibilities can be removed at once, without any product modulus or Kummer extension involving the other r_j. After the exclusions there are >=0.1B candidates for each i. Greedily choose p_i with distinct Q_i: a previously selected Q divides p-1 for at most P^0.45+1 integers p<=P, so K such exclusions cost o(B). Q_i>sqrt(P) and distinct implies Q_i∤p_j-1 for j!=i. Also Q_i are distinct from every r_j. The chosen p_i are automatically distinct.

## 3. Conditional product bound and count

Write ord_(p_i)(2)=r_i Q_i b_i, with exact multiplicities of r_i,Q_i in p_i-1. All 2K private prime factors are distinct and coprime to M0=lcm(2,b_1,...,b_K). Put M=M0 product_i (r_i Q_i)=lcm(2,ord_(p_1)(2),...,ord_(p_K)(2))<=2 P^K<=2 sqrt(Y). For each fixed odd residue modulo M0, CRT makes the K pairs (s mod r_i,s mod Q_i) independent uniform variables modulo M; sign i depends only on its private pair and the fixed cofactor residue. By (1), the fraction surviving all K primes is <=(2/3)^K, uniformly in that cofactor. More generally the number of negative signs stochastically dominates Binomial(K,1/3) conditionally, so the fraction with fewer than K/6 negative signs is exp(-c K) by the elementary Chernoff bound. This gives growing witness multiplicity too.

For s in [Y,1.05Y], counting complete periods plus at most one partial period gives O(Y exp(-c K)+M) such roots. Exclude roots divisible by any chosen p_i at cost O(Y K/P+K), since p_i is comparable to P. Both errors are o(Y exp(-c' K)) because log P grows as (log Y)^(1-a), a<1/10. Thus all but O(Y exp(-c' (log Y)^a)) odd roots in each fixed-ratio block have >=K/6 admissible nonsingular witnesses. Summing geometric blocks up to Y preserves the bound (split below sqrt Y and above sqrt Y; the latter have comparable log and their lengths sum to O(Y)).

## 4. Check and limitations

Exact hosted V8 replay of the elementary finite-field and CRT steps: four (p,r,Q) triples (2267,11,103), (63179,31,1019), (2033939,101,10069), (20256359,101,100279), 16 coset controls, 445880 coset points, eight nonvacuous upper bounds; exact checks for diagonal/off-diagonal second moment, pulled-back moment, zero contribution and failure probability using integer ceilings of sqrt p. Largest case failure fractions 0.499665.. to 0.500052.. versus rigorous tested bound 0.734085. Independent CRT check on odd s for p=67 and 71, individual counts 23 and 15 and joint 345 over period 2310. These are auxiliary checks, not proof of analytic asymptotics; the four triples need not satisfy the asymptotic selection constraints. All primality checks use trial division and modular products are below 2^53. Replay:

    node Yamamura/Research/check_stretched_exponential_square_sieve.js

Standalone Node, repository tests, Lean/Lake/cache/verifier NOT RUN; local lean/lake/elan not installed. The generalized CRT compatibility/uniqueness input is kernel-checked in `Yamamura.Research.ZModCRT`. First remaining formal goal: weighted square-residue moment sum_v (# {t:t^2=v})^2=2r-1 for odd prime r, then the fiber inequality and conditional CRT factorization; Weil, BV, interval BT, effective Chebotarev are further analytic formalization prerequisites. Check exact theorem hypotheses and uniform error bounds independently before any promotion. Next commands in a pinned Lean 4.36.0 checkout:

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No changes to Target, STATUS or proof graph. The remaining obstruction is pointwise existence of a witness for every odd square (the exceptional-set estimate can still leave infinitely many exceptions). The argument does not attempt to convert a density result into a universal claim.

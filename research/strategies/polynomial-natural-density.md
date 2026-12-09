# Natural density and short-window witnesses on polynomial degree sequences

Refs #1, #2, #48, #49. Graph node target, exploration. Primary role: mathematical research. Candidate proof only (Lean not run). Neither fixed target nor active route changed.

## Claim

Fix a nonconstant P in Z[T] of degree d with positive leading coefficient, a residue a mod 4 with P(a)=1 mod 4, a real 0<delta<1, and a fixed positive integer R. Among integers t congruent to a mod 4 in [Y,Y+Y^delta], the proportion for which there are fewer than R distinct primes p satisfying

  p>=5, p not dividing P(t), 2 p^e <= P(t) < 3 p^e,
  (3 P(t) (2^P(t)+1) / p) = -1

for some positive integer e tends to zero as Y tends to infinity. In fact the witnesses may be required to have p<P(t)^eta for any fixed eta>0. Here the exponent e is common to the chosen primes in each proof with a fixed error tolerance, not uniform as the tolerance tends to zero. This implies natural density one of the nonsquare discriminant degrees in every such polynomial sequence (relative to the progression), and upgrades #48's logarithmic density and #49's square-only natural density. The proof uses no GRH, but uses classical analytic theorems. It does NOT establish zero exceptional t.

## 1. Local criterion (independent derivation)

Write n=P(t), F_n=1+sum_{k=1}^n X^k/k and G_n=F_n'=sum_{k=0}^{n-1} X^k. Since the leading coefficient of F_n is 1/n, its discriminant is (-1)^(n(n-1)/2) n Res(G_n,F_n). For q=p^e in the second band and p>=5, q F_n reduces modulo p to X^q(1+X^q/2). Monic quotient determinant reduction commutes with reduction mod p. For p not dividing n, Frobenius permutes the n-1 nontrivial nth roots of unity. The algebraic identity `Res(G,X+X²/2)=2^(-(n-1))G(-2)` is kernel-checked in `Yamamura.Research.QuadraticGeometricResultant`; coefficient reduction/quotient determinant reduction is not. For odd n their product is 1. The resultant therefore reduces to

  Res(G_n,qF_n) = (2^n+1)/(3*2^(n-1)) mod p.

For n=1 mod 4 and nonzero right-hand side, multiplying by the square q^(n-1) changes neither discriminant square class nor valuation parity. Thus the displayed Legendre symbol -1 certifies nonsquareness. If the symbol is zero no witness is claimed. This is #2/#49's criterion; independent finite-field resultant comparisons below.

## 2. Abundant primes with a private factor and a large order factor

Fix distinct sufficiently large odd primes ell_i, i=1,...,K, none dividing the leading coefficient of P. Put L=product ell_i and m=L^2. Choose a_i modulo m by CRT with a_i=1+ell_i mod ell_i^2 and a_i=2 mod ell_j^2 for j!=i.

For each fixed 0<c<1 and sufficiently large X there is a prime p_i in [cX,X] with
- p_i=a_i mod m;
- ell_i divides ord_{p_i}(2);
- a prime Q_i>X^0.55 divides ord_{p_i}(2).

Here is a review of the fixed-parameter large-order argument in #49. Let H=(1-c)X and W=H/phi(m). PNT in the fixed progression gives total sum log(p-1)=(1+o(1))W. Expand log(p-1)=sum_{q^j|p-1} log q over prime powers. Powers q^j<=X^0.49 with q coprime to m contribute (0.49+o(1))W by Bombieri--Vinogradov applied to moduli m q^j, partial summation / prime counting in the fixed window, and sum_{q^j<=z} log q/phi(q^j)=log z+O(1). The q dividing m contribute o(W) since their valuations in p-1 are prescribed (at most one). For q^j>X^0.49 with j>=2, the crude integer count H/q^j+1 suffices: for each j the reciprocal tail over integers q>X^(0.49/j) is O(X^(-0.245)), summing over O(log X) possible j, and the number of powers with j>=2 is O(sqrt(X) log X). The total weighted contribution is o(X). For X^0.49<q<=X^0.55, the short interval Brun--Titchmarsh bound gives at most (2 log(0.51/0.45)+o(1))W, by partial summation using the prime number theorem. Thus more than (0.25+o(1)) W comes from q>X^0.55, and at least (0.25+o(1))W/log X primes have such a factor Q of p-1.

The field K0=Q(zeta_m) cannot contain 2^(1/ell_i): the latter generates a non-Galois degree ell_i field (Eisenstein and nonreal conjugates), whereas every subfield of the abelian Galois field K0 is Galois over Q. Because K0 contains the ell_i-th roots of unity, adjoining 2^(1/ell_i) gives a cyclic degree ell_i extension. In the Frobenius fiber of a_i there is exactly one lift fixing the radical: a_i fixes zeta_ell_i, and the other lifts multiply the radical by distinct roots of unity. This condition is conjugacy invariant (when p=1 mod ell_i, fixing one root fixes all). Chebotarev in this fixed extension therefore gives (1/ell_i+o(1))W/log X primes in that progression for which ell_i does NOT divide ord_p(2); ell_i occurs to exponent exactly one in p-1. Choose ell_i>=11. Finally at most sum_{j<=X^0.45} omega(2^j-1)=O(X^0.90) primes have order <=X^0.45. If Q>X^0.55 divides p-1 but not the order, the order divides (p-1)/Q<X^0.45. Subtract these two exceptional sets from the >0.25 fraction. This proves the existence assertion. All moduli m, ell_i, c are fixed as X grows; no uniform effective Chebotarev or GRH estimate is assumed.

## 3. New second moment lemma: arbitrary polynomial exponent, either sign

For one of these primes p write ord_p(2)=ell Q b. The factors ell, Q, b are pairwise coprime (ell exactly once, Q>sqrt(p)). Use CRT idempotents to write

  2^P(t) = u(t mod b) h^P(t mod Q) g^P(t mod ell) (mod p),

where g,h have orders ell,Q, respectively, and u is nonzero. Let chi be the quadratic character extended by chi(0)=0; H_Q=<h>. For any fixed nonzero u and c in u H_Q define

  S(c) = (1/ell) sum_{v mod ell} chi(1+c g^P(v)).
  Z(c) = #{v mod ell : 1+c g^P(v)=0}/ell.

The polynomial mod ell has degree d and is nonconstant, so every fiber has at most d elements. In particular Z(c)<=d/ell. For v,w with P(v)=P(w) mod ell the product of the two characters is bounded by 1. There are at most d ell such ordered pairs. For unequal values, the sum of chi((1+c g^P(v))(1+c g^P(w))) on c in u H_Q has absolute value <=2 sqrt(p)+1. Indeed expand the subgroup indicator on F_p^* in multiplicative characters and apply the mixed Weil bound to each sum. The distinct nonzero simple roots have nontrivial quadratic exponent regardless of the extra character at zero, so no exceptional trivial-character term occurs. The root count, including zero if the extra character is nontrivial, yields the stated safe bound. Therefore

  (1/Q) sum_{c in u H_Q} |S(c)|^2 <= d/ell+(2 sqrt(p)+1)/Q.

As t mod Q varies, c=u h^P(t) hits each element at most d times (p,Q large enough that leading coefficient nonzero mod Q). Thus by Markov the fraction of t mod Q with |S(c)|>1/4 is at most

  16 d (d/ell+(2 sqrt(p)+1)/Q).

When ell>=4d and |S(c)|<=1/4, for EITHER desired sign sigma in {-1,+1}, at most 3/4 of v mod ell fail to satisfy sigma chi(1+c g^P(v))=-1: the failure fraction is (1+sigma S(c)+Z(c))/2. This is stronger than testing that at least one sign occurs, avoids the divergent reciprocal-prime selection in #49, and permits the extra factor chi(3P(t)) without any assumption that P takes square values.

## 4. CRT sieve in a moving short window

Given epsilon>0 and fixed R, choose K>=R with sum_{j=0}^{R-1} binom(K,j)(3/4)^(K-j)<epsilon/4. Then choose distinct private primes ell_i>=max(11,4d), not dividing the leading coefficient, sufficiently large that sum_i 16d^2/ell_i<epsilon/4. This is possible simply by infinitude of primes. Fix integer e>max(4dK/delta,1/eta) and X=(0.48 P(Y))^(1/e), c=(0.38/0.48)^(1/e). For t in [Y,Y+Y^delta], P(t)/P(Y)=1+o(1); hence for all large Y and p in [cX,X], 2p^e <=P(t)<3p^e and p<P(t)^eta. Choose p_i as in section 2. The primes are distinct because their a_i congruences differ.

Put M0=lcm(4, p_1,...,p_K, Q_1 b_1,...,Q_K b_K) and M=M0 L. No ell_i divides M0: for its own prime it occurs exactly once in the order, for any other prime it does not divide p_j-1, and p_j grow past all ell_i. Thus gcd(M0,L)=1. Among uniform residues t0 mod M0 with t0=a mod4, fix t0 mod lcm(4,b_i) and vary t0 mod Q_i. The two moduli are coprime. Section 3 bounds the bad fraction for i by 16d^2/ell_i+o(1), uniformly in the fixed b residue. Union bound over i gives total <epsilon/4+o(1). Discard residues for which p_i divides P(t0), at most sum_i d/p_i=o(1); the p_i are odd and the degree is d mod p_i.

For each remaining t0 the signs sigma_i=chi_i(3P(t0)) and the c_i are fixed, as both p_i and Q_i b_i divide M0. The coordinates t_i=t mod ell_i are independent uniform under CRT. For each i the fraction failing the i-th witness test is <=3/4 by section 3. The probability of fewer than R successful distinct tests is <=sum_{j=0}^{R-1} binom(K,j)(3/4)^(K-j), by union over the possible successful subsets (and ignoring constraints on success within the subset).

Finally M divides 4 product_i p_i (p_i-1) (since the order divides p_i-1 and M=lcm(M0,L)). Thus M<=4X^(2K)=O(Y^(2dK/e))=o(Y^delta). Counting the residues in the actual interval introduces relative error O(M/Y^delta)=o(1), including conditioning on the class mod 4. The total fraction having fewer than R witnesses is <epsilon for all sufficiently large Y. Since epsilon is arbitrary, the short-window claim follows. Tiling the tail of [1,Y] by intervals with length asymptotic to start^delta (and treating the last truncated interval as O(Y^delta)) gives relative natural density one.

## 5. Validation and remaining obligations

Python 3.13.5, SymPy 1.14.0. Replay: python3 Yamamura/Research/poly_density_check.py. Tested primes 1000<=p<100000 in ascending order, with a qualifying exact order decomposition; stopped after 90 polynomial/coset cases (six qualifying primes, five fixed polynomials, three cosets per prime). 540 pair correlations, 600 CRT identities, 90 polynomial fiber bounds, 34 direct full-degree finite-field resultant comparisons (p<37, second band e=1, n=1 mod4). Exact integer arithmetic, conservative ceil-sqrt bounds. Elapsed 1.39 s, peak RSS 129732 KiB. These finite checks do not prove Weil, Chebotarev, or the asymptotic theorem.

Lean v4.36.0 / Mathlib, lake cache, standard tests and verify.py: NOT RUN. lean/lake/elan absent, git ls-remote fails DNS. The algebraic resultant input is now formalized. First remaining formal goal: monic quotient coefficient/resultant reduction and the second-band instantiation, followed by polynomial fiber bounds and the finite CRT sieve conditional on the precise character moment bound. The analytic inputs (BV, short-interval BT, fixed-field Chebotarev, Weil) require their own formalization or established formal declarations, not new axioms. Next: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. This is an exploratory candidate, no formal declaration or proof-graph change.

Pointwise obstacle: the estimates discard a positive fraction at every fixed tolerance; choosing epsilon as a function of Y would require quantitative parameter control and still does not give a count below 1. No finite or asymptotic density assertion implies a universal witness. The short-window result is useful to constrain any counterexample set but does not settle Yamamura. For a different route, seek a structural obstruction to all cyclotomic resultant factors having even total prime valuations, or a pointwise variable-prime witness theorem.

Classical analytic inputs: standard Bombieri--Vinogradov and Montgomery--Vaughan Brun--Titchmarsh inequalities (see e.g. https://kskedlaya.org/ant/chap-bombieri.html), Chebotarev density, and the mixed multiplicative character Weil bound (Iwaniec--Kowalski, Analytic Number Theory, ch. 11). The original problem and published alternating-group containment reduction: Cullinan--Gajek-Leonard, INTEGERS 25 (2025), A39, https://arxiv.org/abs/2401.14138.

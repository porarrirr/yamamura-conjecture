# Short-window variable-prime sieve for polynomial degrees

Status: mathematical research candidate; the finite-field second-band resultant ingredient is Lean verified, while coefficient reduction and sieve are not. Refs #1, #2, #48, #49, #50, #52. Distinct from global natural/logarithmic density: the estimate is uniform in moving polynomially short intervals. No GRH or quantitative Chebotarev in growing extensions is assumed.

## Claim

Let P in Z[T] have degree d >= 1 and positive leading coefficient. Fix A >= 1 divisible by 4 and a residue a mod A with P(a) = 1 mod 4. Fix 0 < delta < 1 and R >= 1. Call t exceptional if n=P(t)>1 has fewer than R distinct odd primes at which disc(F_n) is a nonsquare in Q_p. Uniformly in T^delta <= H <= T, as T tends to infinity,

    # {T <= t < T+H : t=a mod A, exceptional} = o(H/A).

If gcd(a,A)=1, then also

    # {T <= t < T+H : t prime, t=a mod A, exceptional}
      = o(H/(phi(A) log T)).

The second statement is an absolute upper bound, not a relative density assertion among primes in arbitrarily short intervals (a corresponding lower bound for prime counts need not be known). Both estimates hold for witnesses confined to the second leading-p-power band. In particular any polynomially long interval of odd square roots contains many certified degrees, even if a fixed finite set of witness primes misses entire intervals as in #52.

## 1. The local criterion (from #2/#49, independently tested)

Write G_n=1+X+...+X^(n-1). For p>=5, e>=1, 2p^e<=n<3p^e and p not dividing n, reduction of A_n=p^e F_n modulo p is X^(p^e)+(1/2)X^(2p^e). Since G_n is monic, the multiplication determinant reduces modulo p. Its roots are the nonidentity n-th roots and Frobenius permutes them. For odd n, the exact finite-field resultant against the displayed two-term polynomial is kernel-checked in `Yamamura.Research.OddSquareBandM2`; coefficient reduction of `A_n` to that polynomial is not.

    Res(G_n,A_n) = (2^n+1)/(3*2^(n-1)) mod p.

If n=1 mod 4, disc(F_n)=n p^(-e(n-1)) Res(G_n,A_n). Thus chi_p(3n(2^n+1))=-1 is sufficient (and if the residue is nonzero it decides the local square class). A zero residue is not a certificate.

## 2. Prime selection, with fixed parameters

For fixed K and distinct sufficiently large odd primes r_1,...,r_K, none dividing A or the leading coefficient of P, put L=product r_i. Fix alpha in (1/2,1). For every sufficiently large X there are distinct p_i in [alpha X,X] with

* p_i = 1+r_i mod r_i^2, and p_i = 2 mod r_j^2 for j != i;
* r_i divides ord_{p_i}(2);
* Q_i=P^+(p_i-1)>X^0.55 divides ord_{p_i}(2).

This is the fixed-parameter part of #49's Goldfeld-Chebotarev argument. For clarity, the proof follows. Set m=L^2 and fix the corresponding reduced class modulo m. The sum of log(p-1) over that class in the interval is asymptotic to C X, where C=(1-alpha)/phi(m), by PNT in AP. The contribution of primes dividing m is o(X): their valuations are fixed by the class. The prime-power divisors q^j<=X^0.49 coprime to m contribute (0.49+o(1))CX by Bombieri-Vinogradov, weighted by log q (choose the log-saving exponent sufficiently large; fixed m does not affect the level), and the prime-power Mertens estimate sum log q/phi(q^j)=log z+O(1) up to z. Terms q^j>X^0.49 with j>=2 contribute o(X) even counting all integers in the interval; split q at X^0.245, sum X/q^j+1 and use q<=sqrt X. Primes X^0.49<q<=X^0.55 contribute at most (2 log(0.51/0.45)+o(1))CX by the interval Brun-Titchmarsh inequality and partial summation of the prime Mertens estimate. The remaining log weight is >0.25 CX for all sufficiently large X, so at least 0.25 CX/log X primes have Q_i>X^0.55.

In the fixed Galois extension Q(zeta_m,2^(1/r_i)), the radical extension over Q(zeta_m) has degree r_i: the latter field is unramified at 2, so X^r_i-2 is Eisenstein at any prime over 2. The prescribed cyclotomic automorphism fixes zeta_{r_i}, and exactly one of its r_i lifts fixes the radical. Chebotarev therefore gives (1/r_i+o(1))CX/log X primes in the class for which 2^((p-1)/r_i)=1 mod p. Take r_i>=11 so this removes fewer than the available primes. Finally, if Q_i does not divide ord_p(2), that order is <=X^0.45. Such primes divide product_{1<=j<=X^0.45}(2^j-1), whose logarithm is O(X^0.90); hence their count is o(X/log X). This proves existence. No uniformity in K, r_i, m or alpha is claimed. The r_i congruences make the p_i distinct for K>1.

## 3. Two-sign moment on a subgroup

For a selected prime p write ord_p(2)=r Q b. Here r and Q are distinct odd primes, each occurs to exponent one, and gcd(rQ,b)=1. CRT gives generators g,h of orders r,Q such that

    2^P(t) = u(t mod b) h^P(t mod Q) g^P(t mod r) mod p.

The CRT multipliers are absorbed into the generators and into u. Let V be the image of P modulo r on either all residues or the nonzero residues, depending on the counting problem. Its size J is >=(r-1)/d since the leading coefficient is nonzero mod r. Let H_Q=<h>. For c in a fixed coset u H_Q, define

    W(c) = sum_{v in V} chi_p(3(1+c g^v)).

For distinct v,w the two linear factors have distinct nonzero roots. By character orthogonality on F_p^*/H_Q and the usual Weil bound for mixed multiplicative character sums,

    |sum_{c in u H_Q} chi_p((1+c g^v)(1+c g^w))|
       <= 2 sqrt(p)+1.

Indeed each character-twisted sum over F_p^* has at most three distinct zeros/poles including 0, with nontrivial quadratic exponent at each of the two distinct nonzero roots, so it is not a degenerate perfect-power character sum. The extra 1 allows omission of 0. Diagonal terms are <=Q. Consequently

    (1/Q) sum W(c)^2 <= J + J(J-1)(2 sqrt(p)+1)/Q.

At most a fraction 4/J+4(2 sqrt(p)+1)/Q of coset elements have |W|>J/2. On all other elements, for J>=4, at least J/8 entries have each sign: at most one entry is zero, and the minimum of the two sign counts is (J-Z-|W|)/2 >= J/4-1/2 >= J/8.

As t mod Q ranges over all or over nonzero residues, each c has at most d preimages (P has degree d and leading coefficient nonzero mod Q for large X). Thus the bad fraction of t mod Q, uniformly in t mod b, is at most

    (d Q/(Q-1)) * (4/J + 4(2 sqrt(p)+1)/Q).

This tends to at most 4d/J as X grows. Outside this bad set, at least 1/(8d) of allowed residues t mod r give each sign of chi_p(3(1+2^P(t))). The extra factor chi_p(P(t)) can be either sign; it will be held fixed independently. In contrast to a bound for a single sign, this handles nonsquare polynomial values without an extra assumption.

## 4. CRT counting and short windows

Fix an error tolerance epsilon>0 and required R. Choose K=R*k with k so large that R(1-1/(8d))^k<epsilon/4. Choose the r_i sufficiently large and distinct so J_i>=4 and sum_i 8d/J_i<epsilon/4, avoiding A and the leading coefficient. All these choices are fixed before T increases.

First take H<=eta T for a fixed small eta>0 with P(t)<=1.1 P(T) throughout [T,T+H] for all sufficiently large T; positivity and polynomial growth permit this. P is increasing there. Choose an integer e>4dK/delta, e>=1, and X=(P(T)/2)^(1/e), alpha=(0.8)^(1/e). Then for any t in the window and p_i in [alpha X,X], 2p_i^e<=P(t)<3p_i^e. The primes of section 2 exist for every sufficiently large T. Put

    M = lcm(A, p_1,...,p_K, ord_{p_1}(2),...,ord_{p_K}(2)).
    M <= A X^(2K) = O(T^(2dK/e)) = o(T^(delta/2)).

Take either all residues t mod M in the specified class mod A, or all reduced residues in that class (the latter requires gcd(a,A)=1). Uniform sampling in either space has the following properties.

* Each r_i occurs to the first power in M, is absent from A and all other orders and p_j, and is independent of all other prime-power coordinates. The Q_i are absent from A and all r_j; Q_i occurs to exponent one in ord_{p_i}(2), so varying its marginal while t mod b_i is fixed gives the uniform residues required in section 3. Sharing Q_i across different orders does not matter for the union bound.
* Each p_i is absent from A and every order, including all other orders: p_i> X/2, p_j-1<X, and p_j-1 is even so cannot equal the odd p_i. Thus chi_{p_i}(P(t)) is independent of t mod r_j and the order coordinates. The chance of P(t)=0 mod p_i is <=d/(p_i-1) in either space for large T.

After conditioning on the coordinates other than the r_i, a union bound shows a fraction <epsilon/2 of base configurations are bad for some coset moment or for P(t)=0 mod a selected p_i. (The moment bad events depend only on coordinates other than the r_i.) For every remaining base configuration the r_i coordinates are independent, and each witness event has conditional probability >=1/(8d) regardless of the fixed sign of chi_{p_i}(P(t)). Partition the K primes into R groups of k. Fewer than R witnesses implies that some group has none, with conditional probability at most R(1-1/(8d))^k. Therefore the proportion of exceptional residue classes, either all or reduced, is <epsilon for sufficiently large T.

All t in the window have the band hypothesis. In ordinary counting, each residue class appears H/M+O(1) times, so at most epsilon H/A+O(M/A) exceptional parameters occur. M=o(H) uniformly since H>=T^delta. In prime counting every prime t>=T is coprime to M since M<T. The number of exceptional reduced residues is at most epsilon phi(M)/phi(A). For each such residue, interval Brun-Titchmarsh gives <=2H/(phi(M) log(H/M)) primes. Thus the exceptional prime count is <= (4 epsilon/delta+o(1)) H/(phi(A) log T), uniformly. Let epsilon tend to zero; all previous choices may depend on epsilon, but never on T or H. For eta T<H<=T split into a bounded number of subwindows of lengths comparable to T and at most eta times their left endpoint, and apply the same estimates; alternatively replace delta by delta/2 to absorb rounding.

## 5. Evidence, limitations and handoff

Finite checks: Python 3.13.5, SymPy 1.14.0. Replay python3 Yamamura/Research/short_window_sieve.py. 410 moment tables over 230990 coset elements, including 16 nonvacuous moment bounds; 76 direct modular resultants (32 negative discriminant characters), 499 period translations, 3 exact window-count checks. Elapsed 5.53 s, peak RSS 128916 KiB. These checks do not certify analytic theorems or the final target.

Lean, Lake, Elan unavailable; git checkout failed due DNS, so cache, repository unit tests and scripts/verify.py were not run. The exact two-term resultant declaration is now formalized. First remaining formal obligation: coefficient/monic reduction connecting it to `A_n`; then formalize the finite CRT / moment-to-two-sign counting argument separately. Next commands on a Lean-enabled checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

This does not prove that the exception set is empty. In particular the lower bound H>=T^delta is essential for the period-counting step, and the fixed-parameter prime selection supplies no control at H=1. It does not establish #49's claimed quantitative GRH bound. The remaining obstacle is a pointwise witness or an independent global nonsquareness argument. Target, Result, route, proof graph unchanged.
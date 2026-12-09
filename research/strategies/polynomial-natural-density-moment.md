# Natural density one on arbitrary polynomial degree sequences, uniformly in short intervals

**Status:** mathematical proof candidate; no Lean verification. Refs #1 (target, exploration), #2 (local resultant), #48 (logarithmic density), #49 (natural density for odd squares and private exponent primes). This is a stronger density conclusion than #48, not an individual-degree theorem. **Concurrent overlap:** PR #57 was submitted while this work was in progress and independently derives essentially the same moment/CRT proof (also explicitly bounding witness primes by any fixed positive power of the degree). We retain #59 as an independent audit/replay and elementary Lean candidate, not a separate mathematical breakthrough. The proof below also gives the small-prime bound by taking e > 1/eta for any fixed eta > 0. The proof below independently reconstructs the fixed-parameter prime selection in #49; it does not rely on #49's quantitative GRH claim.

## Exact statement

Let \(P\in\mathbb Z[T]\) have degree \(d\ge1\) and positive leading coefficient, and let \(a\bmod4\) satisfy \(P(a)\equiv1\pmod4\). Fix \(0<\delta<1\) and an integer \(r\ge1\). There is \(c=c(P)>0\) such that, uniformly for \(T^\delta\le H\le cT\), as \(T\to\infty\), the fraction of integers \(t\in[T,T+H]\), \(t\equiv a\bmod4\), for which \(F_{P(t)}\) has fewer than \(r\) distinct prime-local discriminant nonsquare witnesses tends to zero. For larger proportional windows one can subdivide into a bounded number of proportional blocks.

Here a witness means a prime \(p\ge5\), \(p\nmid P(t)\), an integer \(e\ge1\) with \(2p^e\le P(t)<3p^e\), and
\[
 \left(\frac{3P(t)(2^{P(t)}+1)}{p}\right)=-1.
\]
Consequently the exceptional parameters on this progression have relative natural density zero. By the published alternating-group containment, the same conclusion holds for failures of Yamamura's conjecture on this sequence. In particular this covers squares, higher powers, shifted polynomial families, and polynomials of any fixed degree. No GRH is used.

## 1. Discriminant identity

For \(n>0\), \(G_n=\sum_{j=0}^{n-1}X^j=F_n'\), and
\[
 \operatorname{disc}(F_n)=(-1)^{n(n-1)/2}n\operatorname{Res}(G_n,F_n).
\]
For \(n\equiv1\bmod4\), \(p\ge5\), \(p\nmid n\), and \(2p^e\le n<3p^e\), the polynomial \(p^eF_n\) is p-integral and reduces to \(X^{p^e}+X^{2p^e}/2\). Since \(G_n\) is monic, its quotient multiplication determinant commutes with reduction; its roots are distinct nonidentity n-th roots of unity. Frobenius permutes them. Their product is 1, and hence
\[
 \operatorname{Res}(G_n,p^eF_n)\equiv\frac{2^n+1}{3\cdot2^{n-1}}\pmod p.
\]
If the displayed witness symbol is -1 this resultant is a unit, and the discriminant square class is \(3n(2^n+1)\) in \(\mathbb Q_p^\times\). The exponent \(e(n-1)\) and the exponent \(n-1\) of 2 are even. This is the band-2 formula independently checked in the replay.

## 2. Private exponent primes with a large prime factor (fixed parameters)

Choose distinct primes \(\ell_1,\ldots,\ell_K\ge11\), none dividing the leading coefficient of P, and set \(L=\prod_i\ell_i\), \(m=L^2\). For each i choose the reduced residue class \(a_i\bmod m\) by
\[
 a_i\equiv1+\ell_i\bmod\ell_i^2,\qquad
 a_i\equiv2\bmod\ell_j^2\quad(j\ne i).
\]
For every fixed \(1/2<\gamma<1\) and sufficiently large \(X\), there exists \(p_i\in[\gamma X,X]\) in class \(a_i\), with \(\ell_i\mid \operatorname{ord}_{p_i}(2)\) and a prime \(Q_i>X^{0.55}\) dividing that order. In particular, writing \(\operatorname{ord}_{p_i}(2)=\ell_iQ_i b_i\), the factors are pairwise coprime, and no other \(\ell_j\) divides \(p_i-1\).

**Proof of selection, including the large-prime-factor step.** Put \(W=(1-\gamma)X/\varphi(m)\). By the prime number theorem in fixed arithmetic progressions, the sum of \(\log(p-1)\) over the indicated primes is \((1+o(1))W\). Expand it as \(\sum_{q^j\mid p-1}\log q\) with q prime. The fixed q dividing m contribute \(o(W)\) because the prescribed classes fix their valuations. For \(q\nmid m,\ q^j\le X^{0.49}\), the Bombieri–Vinogradov theorem, applied to distinct moduli \(mq^j\) and the two endpoints, gives \((0.49+o(1))W\): partial summation converts the weighted prime theorem to counts; the main sum is \(\sum_{q^j\le X^{0.49}}\log q/\varphi(q^j)=0.49\log X+O(1)\) by Mertens' estimate. The weighted BV error is \(o(X)\) by taking its logarithmic saving sufficiently large, since m is fixed. Higher powers \(q^j>X^{0.49}\), \(j\ge2\), contribute \(o(X)\) even counting all integers in the interval: for each j sum \(X/q^j+1\) over \(q>X^{0.49/j}\), \(q\le\sqrt X\); the tail estimate \(\sum_{k>A} k^{-j}\ll A^{1-j}\) bounds this by \(O(X^{0.755}+\sqrt X)\) up to logarithmic factors. For primes \(X^{0.49}<q\le X^{0.55}\), the interval Brun–Titchmarsh bound applied to modulus mq gives a total at most
\[
 (2\log(0.51/0.45)+o(1))W.
\]
This follows by partial summation of \(\log q/(q-1)\) with denominator \(\log((1-\gamma)X/(mq))\). The coefficient is less than 0.251. Thus more than \(0.25W\) of the log sum is attributable to prime divisors \(q>X^{0.55}\), so at least \(0.25W/\log X\) of the primes p have such a divisor. It is unique, because its square exceeds X.

Exclude p for which \(2^{(p-1)/\ell_i}=1\). The fixed Galois extension \(K_i=\mathbb Q(\zeta_m,2^{1/\ell_i})\) has degree \(\ell_i\varphi(m)\): the radical is not in the abelian cyclotomic field (its degree-\(\ell_i\) real radical subfield is not Galois by Eisenstein); Kummer theory then gives degree \(\ell_i\) over the cyclotomic field. Since \(a_i=1\bmod\ell_i\), exactly one of the \(\ell_i\) Frobenius lifts of \(a_i\) fixes the radical. This property is conjugacy-invariant: the restriction to the splitting field of \(X^{\ell_i}-2\) is trivial. Chebotarev excludes only \((1/\ell_i+o(1))W/\log X\). Finally the number of primes with \(\operatorname{ord}_p(2)\le X^{0.45}\) is \(O(X^{0.90})\), by counting the distinct prime divisors of \(\prod_{j\le X^{0.45}}(2^j-1)\) using \(\omega(2^j-1)\le j\). Any remaining p with the large divisor Q not in the order would have order at most \(X/Q<X^{0.45}\), a contradiction. This leaves a positive proportion of the required primes. All parameters here are fixed before X increases.

Classical references: Bombieri–Vinogradov theorem (Kedlaya, *Analytic Number Theory*, https://kskedlaya.org/ant/chap-bombieri.html); Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973), interval Brun–Titchmarsh; Chebotarev density theorem for a fixed finite Galois extension.

## 3. New weighted second-moment lemma

Let p be an odd prime not dividing 3, let \(\ell,Q\) be distinct odd primes, and \(g,h\in\mathbb F_p^\times\) of orders \(\ell,Q\), respectively. Assume neither divides the leading coefficient of P and both exceed d. Set \(H_Q=\langle h\rangle\) and for \(c\in\mathbb F_p^\times\) define
\[
 S(c)=\frac1\ell\sum_{v\bmod\ell}\chi_p(3(1+cg^{P(v)})).
\]
For every \(u\ne0\),
\[
 \frac1Q\sum_{c\in uH_Q} S(c)^2
 \le \frac d\ell+\frac{2\sqrt p+1}{Q}. \tag{1}
\]

**Proof.** Expand the square into ordered pairs \(v,w\). There are at most \(d\ell\) pairs with \(P(v)=P(w)\bmod\ell\), since each polynomial fiber has size at most d. Their character products are bounded by 1. For every other pair put \(\alpha=g^{P(v)},\ \beta=g^{P(w)}\); \(\alpha\ne\beta\). Orthogonality of characters trivial on \(H_Q\) expresses the sum of \(\chi_p((1+u\alpha x)(1+u\beta x))\) over \(x\in H_Q\) as an average of complete twisted sums over \(\mathbb F_p^\times\). Each has absolute value at most \(2\sqrt p+1\) by Weil's multiplicative-character bound (at most three distinct roots including 0; the two nonzero linear roots have quadratic-character exponents, so the combined polynomial is not a full power of the character order). The factor 3 cancels as \(\chi_p(9)=1\). Dividing by \(Q\ell^2\) proves (1). See Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 11.23.

For each fixed c at most d of the \(\ell\) summands are zero: \(g^{P(v)}=-1/c\) gives at most one exponent class and then at most d preimages. If \(\ell\ge4d\) and \(|S(c)|\le1/4\), both signs occur on at least \(\ell/4\) of the v. Indeed the positive and negative counts have sum at least \(3\ell/4\) and absolute difference at most \(\ell/4\). By Markov's inequality the fraction of c in the coset that fail \(|S(c)|\le1/4\) is at most
\[
 16\left(d/\ell+(2\sqrt p+1)/Q\right).
\]
The map \(z\bmod Q\mapsto u h^{P(z)}\) has fibers of size at most d, so the fraction of z giving a bad c is bounded by
\[
 16d\left(d/\ell+(2\sqrt p+1)/Q\right). \tag{2}
\]
This estimate uses multiplicities of the polynomial value set; it does not require a curve \(P(X)+P(Y)=0\) to have an irreducible component or P to be a permutation polynomial.

## 4. Short-interval theorem

Fix \(\epsilon>0\), \(r\ge1\), \(0<\delta<1\). Choose \(K=rk\) with \(r(3/4)^k<\epsilon/4\). Choose the private \(\ell_i>4d\) so large that \(\sum_i16d^2/\ell_i<\epsilon/4\). These are fixed choices. Choose an integer \(e>2Kd/\delta\), put \(N=P(T)>0\), \(X=(N/2)^{1/e}\), \(\gamma=(0.74)^{1/e}>1/2\). For a fixed small c depending on P, large T and \(0\le H\le cT\), monotonicity and polynomial asymptotics give \(N\le P(t)\le1.10N\) on \([T,T+H]\). Every selected \(p_i\in[\gamma X,X]\) therefore satisfies \(2p_i^e\le P(t)<3p_i^e\) throughout this interval (since \(3\cdot0.37N=1.11N\)). Select the K primes from Section 2. They are distinct by their residue classes.

Write \(o_i=\ell_iQ_i b_i=\operatorname{ord}_{p_i}(2)\), and
\[
 B=\operatorname{lcm}(4,p_1,\ldots,p_K,Q_1b_1,\ldots,Q_Kb_K),\qquad M=BL.
\]
We have \(\gcd(B,L)=1\): the private-prime congruences exclude all \(\ell_j\) from \(Q_i b_i\), and \(p_i>\max\ell_j\) for large X. In particular \(M=\operatorname{lcm}(4,p_1,\ldots,p_K,o_1,\ldots,o_K)\le4X^{2K}\). Thus \(M=O(T^{2Kd/e})=o(T^\delta)\).

Consider the uniform residues \(t\bmod M\) restricted to \(t=a\bmod4\). Fix a baseline residue \(t_0\bmod B\), and write \(v_i=t\bmod\ell_i\). The \(v_i\) are independent uniform residues under CRT. The decomposition of the cyclic subgroup generated by 2 into its coprime-order components gives
\[
 2^{P(t)}=u_i(t_0)h_i^{P(t_0\bmod Q_i)}g_i^{P(v_i)}
 \quad\text{in }\mathbb F_{p_i}.
\]
Here \(u_i\) depends only on \(P(t)\bmod b_i\), and \(h_i,g_i\) have orders \(Q_i,\ell_i\). For a uniformly random baseline residue subject to \(t=a\bmod4\), the marginal \(t\bmod Q_i\) is uniform even after conditioning on \(t\bmod\operatorname{lcm}(4,b_i)\), since \(Q_i\) is odd and coprime to \(b_i\). We do NOT require independence of the different baselines' Q-components. Apply (2) and the union bound. Since \(Q_i>X^{0.55}\), the fraction of baselines for which any i lacks at least \(\ell_i/4\) occurrences of both signs is at most
\[
 \sum_i16d\left(d/\ell_i+(2\sqrt{p_i}+1)/Q_i\right)<\epsilon/3
\]
for large X. Separately exclude baselines with some \(p_i\mid P(t)\); their fraction is at most \(\sum_i d/p_i=o(1)\), by the polynomial fiber bound and CRT with 4. On every remaining baseline, \(\chi_{p_i}(P(t))\) is a fixed nonzero sign. At least one quarter of the independent \(v_i\) give the opposite sign for \(\chi_{p_i}(3(1+2^{P(t)}))\), hence give witnesses.

Partition the K indices into r groups of k. The conditional probability that some group has no witness is at most \(r(3/4)^k<\epsilon/4\). Thus fewer than r witnesses occur for at most \(\epsilon/3+\epsilon/4+o(1)\) of residues. Counting integer points in a length-H interval differs from these residue fractions by \(O(M/H)=o(1)\) uniformly for \(H\ge T^\delta\) (the progression has \(\asymp H/4\) points). This proves the claimed short-interval limit. For natural density partition into proportional intervals, discard an initial segment of arbitrarily small relative length, and use the uniform assertion on the remaining finitely many intervals. For intervals of proportional length larger than cT, subdivide into boundedly many proportional pieces. No uniformity in P, \(\epsilon\), r, or e is claimed.

## 5. Verification and obstruction

Run:
    node Yamamura/Research/polynomial_natural_density.js

Executed the same source in the available V8 isolate (runtime version not exposed). Exact integer finite-field checks: 20 primes with an exponent prime \(\ell\ge23\) and order factor \(Q>p^{0.55}\), five fixed polynomials of degrees 1–5, three cosets each, 300 complete second moments, 55,705 both-sign checks, 300 polynomial pushforward checks, and 730 independent full reduced-polynomial Euclidean resultants. All passed. Tests include character zeros and collisions; they do not verify the analytic asymptotic theorems or imply pointwise coverage. The bound uses a ceiling for \(\sqrt p\).

Lean candidate `PolynomialNaturalDensity.lean` contains only elementary weighted-collision and sign-count lemmas, not the analytic theorem. Lean 4.36.0/cache/harness NOT RUN: lean, lake, elan absent and git clone/ls-remote fails DNS. First unresolved formal goals are the subgroup twisted-character identity, the Weil bound in the needed form, and the fixed-modulus prime-selection argument. Next:
    lake exe cache get
    lake env lean Yamamura/Research/PolynomialNaturalDensity.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The conditional GRH rate asserted in #49 is not established by its displayed fixed-K argument: taking K growing with X also grows the private modulus and radical extension degrees, so fixed-field Chebotarev and fixed-modulus BV error estimates cannot simply be reused. This does not refute the rate; it identifies the additional uniformity obligation. Our proof deliberately fixes every parameter before X grows.

Remaining core obstruction: this proof allows infinitely many isolated exceptional degrees, including sequences sparser than every polynomial parameter interval. Even arbitrary fixed r does not imply a witness for every t. A viable full-proof route must bound the number of bad residues locally in individual t, not just in a complete CRT period, or supply a global arithmetic obstruction to a square discriminant. The fixed-finite-prime escape of #5/#9/#23 prevents replacing the growing prime selection by a fixed finite witness set. No modification to Target, Result, graph, or active route.

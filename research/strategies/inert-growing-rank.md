# Growing simultaneous conductor rank in the third band

Mathematical proof candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871), graph nodes `odd-prime-witness` and `odd-composite-witness`. This is a density theorem for a finite relaxation of the residual condition. The full pointwise quantifier remains open. No GRH input or Lean proof is claimed.

**Main conclusions.** Section 10 gives the strongest quantitative result.
In a third-quarter block of root size $T$, all but $O(T^{1-\delta})$
odd roots have the two independent classes $V_m,V_{m^2}$ even after
discarding primes through $c\log T$. With enough small factors the
same estimate gives rank at least $2c\log T$. This rank holds for a
relative density one of roots passing the second-band tests through
$c\log T\log\log T/\log\log\log T$. Sections 1–6 develop the
estimates with a different factor range and cover every choice of
many large factors. Section 8 is a finite, independently reproducible
rank certificate. Section 11 gives simultaneous results for odd and even indices on fixed power families with a varying base.

## 1. Statement

Take a positive integer $k$, let $T=2^{k/2}$, $X=\log T$ (natural logarithms), and put
$$
 I=(\sqrt{3/2}\,T,\sqrt{7/4}\,T),\quad
 H=\exp(X^{0.53}),\quad Y=X^{0.52},\quad s=\lfloor 0.465\log X\rfloor.
$$
Consider odd integers $m\in I$ subject to this condition. For every prime $5\le r\le Y$ and integer $j\ge1$ with $2r^j\le m^2<3r^j$,
$3(2^{m^2}+1)$ is square modulo $r$, including zero. Call this set $A$. It includes every actual residual root in $I$.

Write $n=m^2$, $F_n=1+\sum_{i=1}^n x^i/i$, $L=\operatorname{lcm}(1,\dots,n)$. For each $d\mid n$ define
$$
 R_d=\operatorname{Res}(\Phi_d,LF_n),\qquad
 V_d=\prod_{1<f\mid d}R_f
     =\operatorname{Res}(1+x+\cdots+x^{d-1},LF_n).
$$
Only $d>1$ is used. For a nonzero integer $b$ define
$$
 K_Y(b)=\prod_{\substack{\ell>Y\\\ell\ {\rm prime}\\v_\ell(b)\ {\rm odd}}}\ell.
$$

**Theorem.** As $k\to\infty$, all but $O(|A|/\log X)$ elements of $A$ have at least $s$ distinct prime factors in $[H,T^{1/4}]$. For each of these typical roots, for **every** choice of $s$ such primes, write $m=B\prod_{i=1}^s q_i$. For
$$
 \mathcal H=\{0,1,2\}^s\setminus\{0\},
 \qquad d_h=B^2\prod_i q_i^{h_i}
$$
all $V_{d_h}$ are nonzero and simultaneously
$$
 K_Y\!\left(\prod_{h\in S}V_{d_h}\right)>\exp(Y)
 \qquad(\varnothing\ne S\subseteq\mathcal H).                    \tag{1}
$$
In fact, the number of roots in the **whole** odd block $I$ admitting even one such choice that fails (1) or has a zero value is $O(T\exp(-c X^{0.53}))$ with an absolute $c>0$. The same relative theorem holds with $A$ replaced by the whole odd block.

Consequently the actual conductor valuation matrix over $\mathbb F_2$, even after deleting every rational prime $\le Y$, has rank at least
$3^s-1>X^{0.51}$ for large $k$ at the typical roots. Indeed the $V$ columns are sums of the $R$ columns. In particular $d_{(2,\ldots,2)}=n$, so (1) gives an odd **total** valuation above $Y$ for the full product $V_n$, whence nonsquare discriminant by the [conductor identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean). Rank alone would not imply this specific column is nonzero. The lower bound on the product of odd-valuation primes need not be a lower bound on any one prime.

[PR #917](https://github.com/porarrirr/yamamura-conjecture/pull/917) uses second-band signs and multiplicative shifts to test all individual conductors of squarefree roots with a fixed number of prime factors. Here the number of selected factors grows, the remaining cofactor is arbitrary, and the columns are divisor products. [PR #460](https://github.com/porarrirr/yamamura-conjecture/pull/460) treats the single third-band discriminant sign in short windows. We use the odd component in the base field of an inert root while holding the complementary component fixed, a deterministic cube with at most $2s$ directions and a centered-moment sieve. The objective is growing rank at a **single degree** after small-prime deletion. All arguments for this variant are given below.

## 2. A bank of inert probes

Let $e=\lfloor 2X^{2/3}\rfloor$, $P=(0.45T^2)^{1/e}$, and
$J=(P,(0.46T^2)^{1/e}]$. Thus $\log P\sim X^{1/3}$, $J\subset(P,2P]$ and $|J|\asymp P/\log^2 P$. Every prime $p\in J$ satisfies $3p^e<m^2<4p^e$ for every $m\in I$.

We need absolute $\theta>0$ and $\gg P/\log^5 P$ primes in $J$ with
$$
 \begin{gathered}
 p\equiv5\pmod{72},\qquad p\equiv4\pmod{13},\\
 \text{all prime factors of }(p-1)/4,\ (p+1)/6
                      \text{ exceed }z=P^\theta,\\
 D=\text{odd part of }\operatorname{ord}_p(3)
                      >\sqrt P\log^{8}P.
 \end{gathered} \tag{2}
$$
Here $(p-1)/4,(p+1)/6$ are coprime to $6\cdot13$ by the congruences.

For completeness we spell out the sieve estimates. In the following elementary truncation, the sieving primes are $5\le r\le z$ omitting 13. For squarefree products $d$ supported there let the count (or nonnegative weight) satisfying every bad event for $r\mid d$ be $W\prod_{r\mid d}g(r)+E_d$. The functions used below are $2/(r-1),1/r,3/r$. The surviving weight is bounded above and below by absolute constant multiples of $W\prod(1-g(r))$, with additive errors
$$
 O\left((1+\log\log z)\sum_{d\le z^{C_*}}|E_d|\right)
$$
for an absolute $C_*$. To see this, group the primes into $(z^{2^{-j-1}},z^{2^{-j}}]$, $j\ge0$. By Mertens each group's sum of $g$ is bounded by an absolute $C_0$ and each survival product is at least some $c_0>0$. For group $j$ use the upper and lower inclusion-exclusion sums $U_j,L_j$ to orders $b_j=2(j+C_1)$ and $b_j-1$. For the exact survival indicators $I_j$, telescoping gives
$$
 \prod U_j-\sum_i (U_i-L_i)\prod_{j\ne i}U_j
 \le\prod I_j\le \prod U_j.
$$
In the independent model the mean of $U_i-L_i$ is at most $C_0^{b_i}/b_i!$. Choose $C_1$ so the sum of these bounds divided by $c_0$ is below $1/4$. Independence between groups now gives the claimed constant factors. The displayed sums involve only $d\le z^{C_*}$, $C_*=\sum_j b_j2^{-j}$, with coefficient sizes at most one plus the number of nonempty groups. This proves the error bound.

Choose $0<\theta<1/(30 C_*)$. For primes in the fixed class modulo $936=72\cdot13$, with weight $\log p$, forbid $p\equiv\pm1\bmod r$. Here $W=|J|/\varphi(936)$ and $g(r)=2/(r-1)$. For each $d$ we sum the errors in $2^{\omega(d)}$ reduced progressions modulo $936d$. The [Bombieri–Vinogradov theorem](https://kskedlaya.org/18.785/bombieri.pdf) at both endpoints gives
$\sum_{d\le P^{1/30}} E^*(936d)\ll_A P/\log^A P$
for every fixed $A$, where $E^*$ is the maximum absolute progression error for primes weighted by $\log p$ in $J$. Removing prime powers from the von Mangoldt version costs $O(P^{1/2+1/30}\log^2 P)$ in total. The weight $2^{\omega(d)}$ is harmless by Cauchy–Schwarz since $E^*(936d)\ll P\log P/d$ by counting integers and $\sum_{d\le P^{1/30}}4^{\omega(d)}/d\ll\log^4 P$ by the Euler product. Thus the lower sieve and Mertens give $\gg P/\log^5 P$ primes before the last condition of (2).

Put $U=\sqrt P/\log^4P$, $V=\sqrt P\log^8P$. The primes with $D\le U$ divide $\prod_{1\le i\le4U}(3^i-1)$, so there are $O(P/\log^9 P)$ by taking logarithms. For $U<D\le V$, each candidate $D$ is $z$-rough. In a dyadic interval of size $M$ in this range the upper sieve with $g(r)=1/r$ and errors $O(1)$ counts $O_\theta(M/\log P)$ candidates. Hence $\sum_D 1/D\ll_\theta\log\log P/\log P$ there. Write $p=4Du+1$. For every sieving prime $r$ the three forms $u,4Du+1,2Du+1$ must all be nonzero modulo $r$ and forbid three distinct classes. Applying the upper sieve to $u$ with $g(r)=3/r$ and errors $O(3^{\omega(d)})$ gives
$$
 \ll_\theta |J|/(D\log^3P)+O(P^{1/10})
$$
possibilities at each $D$, using $3^{\omega(d)}\le d$ on the sieve support. Summing costs $o(P/\log^5 P)$, proving (2).

Write $U_p=(p+1)/6$ and $M_p=D U_p$. For any fixed odd $B\le 2T$, greedily select $l=\lfloor P^{\theta/3}\rfloor$ such primes with $M_p$ pairwise coprime and coprime to $B$. Each prohibited prime $r>z$ removes $O(P/r+1)$ possibilities since $r\mid p\pm1$. There are $O(X+l\log P)$ prohibited primes at any step, by taking logs of the product of $B$ and earlier moduli. This deletes $o(P/\log^5 P)$ candidates. Each $M_p$ is coprime to 24.

## 3. The third-band sign and its dyadic orientations

Fix a selected $p$ and let $\chi$ be its quadratic character. The roots $\alpha,\alpha^p$ of $2x^2+3x+6$ are in $\mathbb F_{p^2}\setminus\mathbb F_p$, since
$(-39/p)=(p/3)(p/13)=-1$. Their product is $3$ and $(3/p)=-1$. The 2-part of the order of $3$ is 4, so that of $\alpha$ is 8, as $\alpha^{p+1}=3$ and $v_2(p+1)=1$.

Since $p^e F_n\bmod p=(x+x^2/2+x^3/3)^{p^e}$, the resultant with the monic polynomial $1+x+\cdots+x^{d-1}$ gives
$$
 \chi(V_d)=\chi\!\left(N\left(\frac{1-\alpha^d}{1-\alpha}\right)\right)
 \quad(d\mid n,\ d>1),                                        \tag{3}
$$
where $N$ is the finite-field norm to $\mathbb F_p$. The scalar contributes a square since $d-1$ is even, the monomial has resultant 1 and the $p^e$ power is odd. Evaluating at the roots with their multiplicities works even if the geometric polynomial has repeated roots in reduction. All factors in (3) are nonzero because $d$ is odd. In particular all the $R_f$ for $1<f\mid n$ are units at $p$ by taking $d=n$.

Decompose $\alpha=y c$ where $y$ is its component of order dividing $(p-1)/4$, and $c$ has order dividing $24U_p=4(p+1)$. These two moduli are coprime with product $p^2-1$. We have $y\in\mathbb F_p^\times$ and $\operatorname{ord}(y)=D$ because the odd part of $3=\alpha^{p+1}$ is $y^2$ in the cyclic decomposition. The 2-component of $c$ has order 8.

Fix odd residues of each $q_i$ modulo 24 and any residues modulo $U_p$. They fix $c_h=c^{d_h}$. Independently let $u_i=q_i\bmod D$ be uniform units in $G=(\mathbb Z/D)^\times$. Replacing $y$ by $y^{B^2}$ preserves its order, and we use the new $y$ below. Up to a fixed sign (3) on $d_h$ is
$$
 f_h(\boldsymbol u)=
 \chi\big((1-c_h y^{L_h})(1-c_h^p y^{L_h})\big),
 \qquad L_h=\prod_i u_i^{h_i}.
$$
The four elements
$$
 c_h,\quad c_h^p,\quad c_h^{-1},\quad c_h^{-p}                 \tag{4}
$$
have pairwise distinct 2-components. Indeed $p\equiv5\bmod8$ and the four odd residues $1,5,-1,-5$ are distinct modulo 8.

## 4. Uniform separation when the number of factors grows

For each nonempty $S\subseteq\mathcal H$ and either sign $\sigma$ we prove
$$
 \Pr\left(\prod_{h\in S}f_h=\sigma\right)\ge
            2^{-2s-4} .                                       \tag{5}
$$
All probabilities here are for the single-row residue model in §3.

**Character estimate.** Let $C$ consist of the first two elements of (4), or all four, for a single $h$. Take a list $\mathcal M$ of powers of 2 with its maximum occurring exactly once and set
$$
 g(w)=\chi\left(\prod_{M\in\mathcal M}\prod_{a\in C}
                                  (1-a\,y^{Mw})\right).
$$
For $\sum M\ll_\theta X^2$ we have $\mathbb E_{w\in G}g(w)=o(1)$ uniformly. Indeed $G$ has fraction $1-O_\theta(P^{-\theta})$ among residues modulo $D$, since every prime factor exceeds $P^\theta$ and $\omega(D)\le 2/\theta$. On all residues replace $y^w$ by $z^{J_0}$ for $z$ uniform in $\mathbb F_p^\times$, $J_0=(p-1)/D$. The resulting polynomial belongs to $\mathbb F_p[z]$ by Frobenius stability. Each factor for $M$ has simple roots with 2-part of order $8\cdot 2^{v_2(J_0)} M$, since $p\nmid J_0M$ and each $a$ has 2-part of order 8. At the unique maximum none of these roots are shared with a smaller power, nor with another $a$ at that same power. The polynomial therefore has a simple root. The [Weil character bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14) bounds the absolute mean by
$O((\sum M)\sqrt p/D+1/p)=o(1)$ by (2) and $\log P\sim X^{1/3}$.

We also have $|\mathbb E_{t\in G}g(t^2)|\le1/2$ for large $X$ with the same list hypotheses. Average over the substitutions $t\mapsto 2^j t$ for $0\le j<R$, where $R$ is fixed and $R>16\cdot 2^{2/\theta}$. By Cauchy–Schwarz and the bound $2^{\omega(D)}$ for the number of square roots of a unit modulo $D$,
$$
 |\mathbb E_t g(t^2)|^2
 \le 2^{\omega(D)}\,\mathbb E_{w\in G}
        \left|R^{-1}\sum_{j=0}^{R-1}g(4^j w)\right|^2
 \le 2^{2/\theta}(1/R+o(1)).
$$
For $j\ne j'$ the union of the two scaled lists still has a unique maximum, and its sum is $O_\theta(X^2)$, giving the last bound.

**Deterministic shifts.** For an integer direction $v\in\mathbb Z^s$ put
$\tau_v(\boldsymbol u)_i=2^{v_i}u_i$ in $G$. Taking the product of a sign function with its translate cancels every factor with $h\cdot v=0$. Across several directions use the product over all subset sums of those directions, with multiplicities. A factor orthogonal to any one of them cancels by pairing. All shifts preserve the uniform measure.

If all $h\in S$ have even entries, write $h=2a$ with $a$ binary, and choose $a_0$ with inclusion-maximal support among these vectors. Use the $r=|\operatorname{supp}(a_0)|$ unit directions of that support. Every other vector misses a selected coordinate and cancels. The product at the $2^r$ vertices is $g(t^2)$, with $t=L_{a_0}$ uniform in $G$, $C$ the first pair in (4) for $2a_0$, and the multipliers $4^{|E|}$ over subsets $E$ of the $r$ directions. The maximum is unique and their sum is $5^r\le X^2$. Thus this product is negative with probability at least $1/4$. Since $r\ge1$, a negative product requires both signs among the vertices. The union bound gives probability at least $1/(4\cdot2^r)$ for each sign at one uniform input.

Otherwise choose $i$ with $h_i=1$ for some $h\in S$. Multiply the original sign product by its translate under $u_i\mapsto-u_i$. Only terms with $h_i=1$ remain. For each such $h$ the paired function is, up to a fixed sign, the four-element expression of (4) at $w=L_h$, with just multiplier 1. This uses $1-a/Y_0=(-a/Y_0)(1-a^{-1}Y_0)$ for $Y_0=y^{L_h}$, with the two factors of $Y_0^{-1}$ giving a square.

Fix one remaining vector $h_0$. For each $j\ne i$ and each $b\in\{0,1,2\}\setminus\{(h_0)_j\}$ use the direction $e_j-b e_i$, reversed if necessary so that its dot product with $h_0$ is positive. It kills every remaining vector with $h_j=b$. Across $r=2(s-1)$ directions only $h_0$ survives. The resulting product, up to a fixed sign, is $g(L_{h_0})$ with $L_{h_0}$ uniform, and multipliers $2^{\sum_{v\in E}h_0\cdot v}$ over all subsets $E$. The dot products are 1 or 2. The maximum is unique and the sum is at most $5^{2s}\le X^2$. Thus the product is negative with probability at least $1/4$ for large $X$. It involves $2^{r+1}$ translates of the original sign, including the negation operation. Again each sign occurs with probability at least $1/(4\cdot 2^{r+1})$. This includes $s=1$, and proves (5).

## 5. Moment sieve for each product and twist

Fix $B$, the odd residues modulo 24 of the $s$ variables, a nonempty $S$, and a positive integer $b$ with $\log b\le 3Y$. Use the bank of §2 omitting primes dividing $b$. Its remaining size $l'$ satisfies $l'\ge l/2$ since at most $O(Y)$ primes are omitted. For a row $p$ sample each variable uniformly modulo $M_p$. Define $Z_p$ to be the indicator that all variables are units modulo $D$ and that the sign of
$b\prod_{h\in S} V_{d_h}$
computed by (3) is negative. Here the local expression defines a periodic function even on lifts that do not themselves give eligible roots. Its agreement with the actual integers is needed only at the eligible tuples. Since $D$ and $U_p$ are coprime, the probability of the unit condition is $1-O_\theta(sP^{-\theta})$ and (5) holds conditional on it and on the $U_p$ residues. Hence the model mean $\mu_p$ is at least $\delta=2^{-2s-5}$.

Consider any box $\prod_i [A_i,2A_i)$ with dyadic $A_i\ge H/2$. Sample each integer coordinate independently in its interval with its fixed residue modulo 24. Set
$$
 a=\left\lfloor X^{0.53}/(40\log(2P))\right\rfloor .
$$
For any at most $2a$ rows the period product $Q$ is at most $(2P)^{4a}\le H^{1/10}$. All these moduli are coprime to 24 and pairwise coprime. Counting each residue in an interval gives total variation distance $O(sQ/H)$ between the sampled residues and the independent uniform model on these rows. This comparison works for repeated factors of a moment as well, since the number of distinct rows only decreases.

In the independent model the $2a$-th moment of $\sum_p(Z_p-\mu_p)$ is at most $(2a)^{2a}(l')^a$. Terms containing a singleton row have expectation zero. Every remaining term has at most $a$ distinct row indices and absolute value at most one, so the bound follows by partitioning the $2a$ positions according to their labels and assigning the distinct indices. In the box model the moment differs by $O(sH^{-9/10}(l')^{2a})$, by comparison term by term. Thus the fraction with no negative test is at most
$$
 \left(\frac{(2a)^2}{l'\delta^2}\right)^a+
 O(sH^{-9/10}\delta^{-2a})
 \ll \exp(-c_1 X^{0.53})                                      \tag{6}
$$
for an absolute $c_1>0$. Indeed $\log l'\gg_\theta X^{1/3}$, $\log(2a/\delta)=O(\log X)$ and $a\asymp X^{0.53-1/3}$. This bound does not assume that the actual prime factors are random or independently distributed.

All $V_{d_h}$ are positive at eligible tuples, since each resultant is a product over complex conjugate pairs with no real roots in the first polynomial and is nonzero by (3). If (1) fails for $S$, take $b$ to be the positive squarefree kernel of the product. Then the twisted product is a square and has no negative test. Also $\log b\le Y+\sum_{\ell\le Y,\ \ell\ {\rm prime}}\log\ell\le 3Y$ for large $Y$ by the prime number theorem. We may therefore sum (6) over all twists and subsets, at a cost of at most
$$
 \exp(3Y)\,2^{3^s}=\exp(o(X^{0.53})),
$$
since $0.465\log 3<0.52$. The proof even supplies a negative test for every such twist at the good tuples.

For each $B\le2T$, retain just boxes meeting the required tuples. Then $\prod_i A_i\le2T/B$ and there are at most $(C X)^s$ boxes, for an absolute constant $C$. Allowing all integer points in a retained box only enlarges the exceptional count. Summing also over the at most $24^s$ residue choices and over $B$, using $\sum_{B\le2T}1/B\ll X$, gives $O(T\exp(-c X^{0.53}))$ as asserted. We counted ordered tuples, so the bound applies even to roots admitting just one exceptional choice of factors.

## 6. Conditioning on small second-band tests

Let $M=\operatorname{lcm}(2,r-1:5\le r\le Y,\ r\ {\rm prime})$. Then $\log M=O(Y)$ by the prime number theorem applied to $\operatorname{lcm}(1,\ldots,\lfloor Y\rfloor)$. The class $1\bmod M$ passes all specified tests since $2^{m^2}\equiv 2\bmod r$ there. Hence $|A|\gg T/M$, and (6) after summation costs $o(|A|/\log X)$.

To check typical factor counts within $A$, partition $I$ at $\sqrt{2r^j},\sqrt{3r^j}$ for the tested primes and powers. There are $O(Y)$ cuts, since each endpoint type can occur at most once for each prime in the block. Discard the cut points and cells of length below $T/(M^2 X^2)$. They contain $O(Y+YT/(M^2 X^2))=o(|A|/\log X)$ integers. On each remaining open cell $A$ is a union of classes modulo $M$. Each such class has $N\gg T/(M^3 X^2)=T^{1-o(1)}$ elements in the cell.

Sample uniformly from one such progression. For any prime $q\in[H,T^{1/4}]$ the probability of divisibility is $1/q+O(1/N)$ since $q> M$. For distinct primes $q,q'$ in that range the joint probability is $1/(qq')+O(1/N)$. Thus the number of distinct such factors has mean
$$
 \sum_{H\le q\le T^{1/4}}\frac1q+O(T^{1/4}/N)
     =0.47\log X+O(1)
$$
by Mertens, and variance $O(\log X+T^{1/2}/N)=O(\log X)$. Chebyshev's inequality gives a fraction $O(1/\log X)$ with fewer than $s$ factors, uniformly in every retained progression. Summing proves the theorem. For the whole odd block one can use the same calculation with modulus 2.

## 7. Remaining pointwise question

An odd root with square discriminant in the true residual set must either lack $s$ factors in the specified range or belong to the exponentially sparse exceptional set of §5. For roots with enough factors, square discriminant would force all the untwisted signs for $S=\{(2,\ldots,2)\}$ to be positive at every selected probe. None of the third-band primes here is itself used as an odd valuation. The proof certifies odd valuations elsewhere by excluding rational squares.

The density bound is relative to $A$, which only enforces second-band conditions through $Y$. The full residual set could be empty or concentrated entirely inside the exceptions. Excluding simultaneous positive third-band signs for a **prescribed** residual root, or finding another test for such a root, is still open. In particular this argument does not settle prime-power roots without enough distinct factors.


## 8. Exact control with a repeated prime factor

The following finite certificate tests all individual conductors, including the ones omitted by the grouping in §1. For
$$
 m=7245=3^2\cdot5\cdot7\cdot23,\qquad n=52\,490\,025,
$$
all $5\cdot3^3-1=134$ classes of $R_f$ for $1<f\mid n$ remain independent after deleting every valuation at primes $\le270$. Thus each of the $2^{134}-1$ nonempty subproducts has an odd valuation above 270. This root is in strict Q3 and passes the second-band tests at all primes through 270. Those applicable are $11,17,29,67,71,263,269$. The test at 271 is negative, so this is **not** a residual example. The finite certificate does not use the asymptotic size or roughness conditions of §§1–2.

Run `python3 Yamamura/Research/check_inert_growing_rank.py` with assertions enabled (checked with Python 3.12.16, standard library only). The script enumerates every prime $n/4<p<n/3$ in the congruence class of (2) by trial division. It computes (3) by trace doubling and checks it by an independent powering in the quadratic quotient. Of the 893 probes, 450 give a negative sign on $V_n$.

The sign matrix has one row per probe, with a negative Legendre symbol encoded by 1. First include the 57 columns of the primes through 270, then adjoin the 134 columns of the $V_d$, in increasing order of $d>1$ dividing $n$. Every symbol is checked nonzero. The two ranks are 55 and 187. This difference of 132 is the maximum possible **for these third-band rows** since the rational values of $N((1-\alpha^d)/(1-\alpha))$ before reduction at $d=3,5$ are $13/4,781/16$ respectively, and $781=11\cdot71$. Both of those signs already lie in the small-prime span.

Now add the first eight primes above $n/5$.
$$
 10498021,\ 10498031,\ 10498043,\ 10498049,\
 10498079,\ 10498133,\ 10498139,\ 10498151.
$$
These are in $4p<n<5p$. Reducing $pF_n$ gives $(xK(x)/4)^p$ with $K(x)=x^3+(4/3)x^2+2x+4$. As in (3), the sign on $V_d$ equals that of the determinant of multiplication by $(x^d-1)/(x-1)$ in $\mathbb F_p[x]/K$. The script uses the ratio of determinants since multiplication by $x-1$ has determinant $-K(1)=-25/3$. The augmented ranks are 57 and 191, a difference of 134.

Indeed, if a nonempty product of the $V_d$ had no odd valuation above 270, its positivity would make it a square times a product of the 57 small primes. Its sign column would lie in their span, contradicting this rank difference. Finally the map from $R_f$ columns to $V_d$ columns is unitriangular over $\mathbb F_2$ in the chosen order. This proves the assertion for the individual conductors, and implies there are at least 134 distinct primes above 270 with nonzero parity rows across them. It does not say that all those primes have odd total valuation in $V_n$.


## 9. Independence from smaller conductors and larger deletion cutoffs

The conclusion of §1 also holds after multiplying the product in (1)
by any subproduct of the individual $R_d$ with $1<d\mid n$ and $d\le Y$.
Indeed all these $d$ divide $B^2$ since $q_i\ge H>Y$. At each probe,
(3) determines the signs of $V_d$ for $d\mid B^2$, hence also of the
individual $R_d$ by divisor inversion. They are units, and these signs
depend on $B,p$ alone within the current band. They therefore give a
fixed sign twist per row in §5, still covered by (5). The extra choices
cost at most $2^{\lfloor Y\rfloor}=\exp(o(X^{0.53}))$. This gives the
same rank lower bound even in the quotient by the span of those
small-conductor columns.

One can also raise the cutoff for deleting **rational prime rows**
to $\eta\log n$ for an absolute $\eta>0$. This is a consequence of
[the neutral-band conductor bound, #500 §2](https://github.com/porarrirr/yamamura-conjecture/blob/e0e9007051faa8b4ee0badcb8e24a8eade23da68/research/strategies/neutral-band-kummer-conductor.md),
with base field $\mathbb Q$. Indeed for every prime $n/2<p\le n$ the
reduction of $LF_n$ is $(L/p)x^p$. For $d>1$ each $R_d$ is then a
nonzero square modulo $p$, by the even degree and unit constant term
of $\Phi_d$. Thus every nonsquare product $C$ of such conductors
is locally square at every prime in that interval. The cited paper
bound gives $K_2(C)>n^c$ for all sufficiently large $n$ and a fixed
$c>0$. Taking $\eta=c/4$, the product of primes through $\eta\log n$
is at most $n^{2\eta}$ for large $n$ by the prime number theorem.
Consequently $K_{\eta\log n}(C)>n^\eta$. Applied to the products
above, this preserves independence in the stated quotient. This last
step uses the external analytic input of #500 only for the enlarged
cutoff.

## 10. Linear rank in the logarithm and a two-column bound without factor hypotheses

The variable in the moment argument need not be a prime. We can use the entire cofactor of a small divisor of $m$, leaving much longer intervals for that variable. This gives a power saving in the number of exceptions. We also increase the range of second-band tests on which the rank theorem can be conditioned.

**Theorem.** There are absolute $c,\delta>0$ with the following properties for all sufficiently large $T=2^{k/2}$. Keep $X=\log T$, $I$ as in §1 and put
$$
 Y_*=cX,\quad Z_*=cX\log X/\log\log X,\quad
 u_*=\lceil\log(cX)/\log 3\rceil.
$$
For all but $O(T^{1-\delta})$ odd $m\in I$ the following holds simultaneously for every $0\le u\le u_*$ and every choice of $u$ distinct prime factors $r_j$ of $m$ in $(X^2,\exp(X^{0.92})]$. Define
$$
 R=\prod_{j=1}^u r_j,\qquad Q=m/R,\qquad
 \mathcal D=\{a:a\mid R^2\}.
$$
The $2\cdot3^u$ columns
$$
 V_{Q^h a},\qquad h=1,2,\quad a\in\mathcal D                   \tag{8}
$$
are independent after deleting every valuation at primes $\le Y_*$ and taking the quotient by the span of **all** $V_a$ with $1<a\mid R^2$. More precisely, multiply a nonempty subproduct of (8) by any subproduct of those $V_a$. The resulting integer $C$ satisfies
$$
                    K_{Y_*}(C)>\exp(Y_*).                     \tag{9}
$$
All these $V$ values are computed using the same $LF_n$ at $n=m^2$, even for small subscripts. No coprimality of $Q$ and $R$ is required. Since $R^2\le\exp(2u_* X^{0.92})\le\exp(X^{0.93})$ and $Q\ge T/R>R^2$ for large $T$, the listed subscripts are distinct and divide $n$.

* At $u=0$ we have $R=1$ and $Q=m$. Thus $V_m,V_n,V_m V_n$ all satisfy (9) outside the same power-saving exceptional set, **without any factor condition on $m$**. For prime $m$ this gives independence of the two individual conductors as well.
* Let $A_*$ be the odd roots in $I$ passing every second-band test of §1 through $r\le Z_*$. Outside $O(|A_*|/\log X)$ exceptions these roots admit $u=u_*$ and satisfy the theorem, giving rank at least $2c\log T$ even in the stated quotient. The same relative bound holds for the entire odd block. The full product $V_n$ occurs in (8) at $h=2,a=R^2$.

### Probe supply

Take $e=\lfloor 2X^{0.05}\rfloor$ and define $P,J$ from $e$ by the same formulas as §2. Then $\log P\sim X^{0.95}$ and $|J|\asymp P/X^{0.05}$. In (2) strengthen the lower bound for $D$ to $\sqrt P\exp(X^{0.94})$. The same sieve gives $\gg_\theta |J|/\log^3 P$ probes. The initial lower sieve main term has this size after division by $\log(2P)$, the small-order cost $O(P/\log^9 P)$ is negligible, and the enlarged intermediate range has $O(X^{0.94})$ dyadic pieces. Its rough candidates have reciprocal sum $O_\theta(X^{0.94}/\log P)=o(1)$. The three-form sieve therefore removes $o(|J|/\log^3 P)$ in its main term, and the total of its errors is $O(P^{1/10}\sqrt P\exp(X^{0.94}))$, also negligible. Select $l=\lfloor P^{\theta/3}\rfloor$ rows as in §2 with $B=1$.

### Signs with odd multipliers

Fix $R$. In one row fix the odd residue of $Q$ modulo 24 and its residue modulo $U_p$ as in §3, and put $t=Q\bmod D$ uniform in $G$. With $\alpha=y c_0$ in the decomposition of §3 and $\gamma_h=c_0^{Q^h}$, the sign for $(h,a)$ up to a fixed sign is
$$
 \chi\left(\prod_{b\in\{\gamma_h,\gamma_h^p\}}
       \big(1-(b\,y^{t^h})^a\big)\right).                     \tag{10}
$$
The $\gamma_h$ are fixed because the order of $c_0$ divides $24U_p$. The extra $V_a$ in (9) also have fixed signs by (3), independently of the sampled $t$.

For a nonempty subproduct involving $h=1$, pair its signs at $t,-t$. All $h=2$ factors cancel. The remaining product, up to a fixed sign, has the form
$$
 F(w)=\chi\left(\prod_{a\in E}\prod_{b\in C_0}
                 \big(1-(b\,y^w)^a\big)\right)                \tag{11}
$$
at $w=t$, for a nonempty $E\subseteq\mathcal D$ and $C_0$ the four orientations of $\gamma_1$ from (4). This uses the same reciprocal identity as §4, now applied after raising to $a$. If only $h=2$ factors occur, the original product is (11) up to a fixed sign at $w=t^2$ with $C_0=\{\gamma_2,\gamma_2^p\}$.

We verify $\mathbb E_{w\in G}F(w)=o(1)$ and the same for $F(4^i w)F(4^j w)$ with distinct bounded nonnegative $i,j$. As in §4 replace $y^w$ by $z^{J_0}$ and consider the resulting polynomial. Use the largest scaling $M$ of the argument, either 1 in the first case or $\max(4^i,4^j)$ in the second. Fix one $b\in C_0$ and choose a root of $b z^{J_0 M}=\xi$ where $\xi$ has order $\max E$ in the algebraic closure. This order is odd and smaller than $p$. The root is simple in the factor at $a=\max E$ since $p\nmid aJ_0M$. It cannot occur at a smaller $a$ with the same $b,M$. A different $b$ at the same scale is excluded by its distinct 2-component. A smaller scale is excluded because the 2-part of the order of the root equals $8\cdot 2^{v_2(J_0)} M$. Thus the polynomial has a simple root. The Weil bound for the mean is
$$
 O_\theta\big(|\mathcal D|\exp(X^{0.93})\sqrt p/D+1/p+P^{-\theta}\big)
 =o(1)
$$
for all the fixed scales used in §4. The square averaging there gives $|\mathbb E_t F(t^2)|\le1/2$ for large $X$. Consequently either sign for any nonempty subproduct occurs with probability at least $1/8$. In the case involving $h=1$, the two paired signs differ with probability $1/2+o(1)$, so the bound applies to each sign at a uniform input.

### Power saving

Initially allow any $0<c<1/100$. For fixed $R$, sample odd integers $Q$ in dyadic intervals intersecting $I/R$, each of scale at least $T^{1/2}/2$ since $R=T^{o(1)}$. Apply the one-variable form of §5 with $H=T^{1/2}$, moment parameter $\lfloor X/(80\log(2P))\rfloor$ tending to infinity, lower bound $1/16$ for the probability of a negative test including the unit condition, and twists through $\exp(3Y_*)$. In particular, (10) was only estimated on units modulo $D$, but in the moment comparison all residues are sampled and a nonunit simply scores zero. The period product for each moment term is at most $T^{1/20}$. For each fixed choice of subproducts and twist, (6) bounds the exceptional fraction by $\exp(-c_2 X)$ for some absolute $c_2>0$ independent of $c$, reducing $c_2$ if necessary. The signs of the extra $V_a$ are fixed in every row and change none of these bounds.

The subproducts and twists cost at most
$$
            2^{3\cdot 3^{u_*}}\exp(3cX)\le \exp(10cX)
$$
since $3^{u_*}\le 3cX$. Failure of (9) is covered by one such twist as in §5. There are at most $\exp(X^{0.93})$ possible integers $R$, a bounded number of dyadic intervals at each $R$, and at most $O(T)$ lifts per interval before imposing the tests. Fix $c$ small enough that $10c<c_2/4$. The resulting exceptional count is $O(T^{1-\delta})$, for example with $\delta=\min(c_2/2,1/10)$. This argument does not count only prime values of $Q$. Sampling arbitrary integers is what gives the power saving.

### Conditioning at the larger cutoff

We give a modest bound for the joint modulus that suffices here. For a large real $Z$ let $M(Z)$ be the least common multiple of 2 and $p-1$ over primes $5\le p\le Z$. Then
$$
               \log M(Z)\ll Z\log\log Z/\log Z.               \tag{12}
$$
Indeed prime powers of exponent at least two contribute $O(\sqrt Z\log Z)$ to the logarithm, and primes through $Z/\log^2 Z$ contribute $O(Z/\log^2 Z)$ by Chebyshev. A larger prime factor $v$ requires primes $v,av+1$ with $1\le a\le\log^2 Z$. For fixed $a$ use the upper sieve of §2 on $v\le Z/a$ at level $z=Z^\theta$, with the same sieving primes as there. The two forms avoid two residue classes for each sieving prime $r\nmid a$ and one for $r\mid a$; both forms exceed $z$ for the pairs being counted. The same truncation proof applies with $g(r)=2/r$ or $1/r$, and errors $O(2^{\omega(d)})$. The upper bound is
$$
 \ll_\theta \frac{Z}{a\log^2 Z}
        \prod_{\substack{r\mid a\\r\ge5,\ r\ \mathrm{prime}}}
               \left(1+\frac1{r-2}\right)+O(Z^{1/10}).
$$
The sum of the displayed product divided by $a$ over $a\le A$ is $O(1+\log A)$ by expanding over squarefree divisors and using convergence of $\prod_{r\ge5}(1+1/(r(r-2)))$ over primes. Summing and charging $\log Z$ per prime proves (12).

Take $M=M(Z_*)$. By (12), $\log M\ll c X$, so on decreasing $c$ again we have $M\le T^{\delta/4}$. The class $1\bmod M$ still passes all the tests in question, giving $|A_*|\gg T/M$. Partition into cells as in §6. There are $O(Z_*)$ cuts. Discard the endpoints and cells of length below $T/(M^2X^3)$ at a cost $o(|A_*|/\log X)$. On each retained class the number of points is $\gg T/(M^3 X^3)$, which exceeds $T^{1/2}$ for large $T$. Every prime in $(X^2,\exp(X^{0.92})]$ is coprime to $M$ because it exceeds $Z_*$. The two divisibility moments from §6 therefore give mean $0.92\log X-\log\log X+O(1)$ and variance $O(\log X)$ for the number of these prime factors. The counting errors in the second moment are $O(\exp(2X^{0.92})/T^{1/2})=o(1)$. Since $1/\log 3<0.92$, Chebyshev's inequality gives relative error $O(1/\log X)$ for finding the required $u_*$ factors. The power-saving exceptional set is also negligible relative to $|A_*|/\log X$. The whole-block claim follows with modulus 2.

The exceptional bound at $u=0$ is absolute, so it gives a specific new third-band restriction even when there are no suitable small factors. It still permits exceptional prescribed roots. In particular $Z_*$ is much smaller than the full range in the definition of a residual root, and no relative estimate inside that full set follows.


## 11. Even-power towers with a varying base

There is also a power-saving version on much thinner inputs. Fix any integer $b\ge1$ and consider odd integers $q$ with $m=q^b\in I$. For $d\mid n=q^{2b}$ keep the normalization $V_d$ at this same $n$. For some $c_b,\delta_b>0$, all but
$$
                      O_b(T^{(1-\delta_b)/b})
$$
such $q$ simultaneously have the following property. Write $Y_b=c_b X/b$. For every odd $i$ and even $j$ in $[1,2b]$, each of
$$
                 V_{q^i},\quad V_{q^j},\quad V_{q^i}V_{q^j}
$$
has $K_{Y_b}>\exp(Y_b)$. This includes the full $V_n$. The same absolute bound applies to prime bases. For prime $q$ this gives the bound on **each individual** $R_{q^h}$, and on every product of consecutive layers of odd length, since such a product from layer $a$ through layer $h$ is $V_{q^h}/V_{q^{a-1}}$ with $V_1=1$ and the two exponents have opposite parity. The odd valuation supports of a quotient and product coincide. This is a simultaneous pairwise result across the two parities, with no claim of full rank $2b$. Compare the positive-density full-rank construction in [#739](https://github.com/porarrirr/yamamura-conjecture/pull/739).

Use the probes from §10 with $R=1$ and sample $q$ itself. With $t=q\bmod D$ uniform in $G$ and its other residues frozen, the sign on $V_{q^h}$ has the form (10) with $a=1$ and exponent $h$. Pairing $t,-t$ in an odd-even product cancels the even exponent and leaves the four-orientation function (11) evaluated at $w=t^i$, up to a fixed sign. For a single column one uses the two orientations at $w=t^h$.

For any $1\le h\le2b$ the map $t\mapsto t^h$ on $G$ has fibres of size at most $h^{\omega(D)}$, by cyclicity at odd prime powers. Repeat the square averaging in §4 with $2^j t$ as before but scales $2^{hj}$ in place of $4^j$. Choose the number of shifts greater than $16(2b)^{2/\theta}$, fixed independently of $T$. The same unique-maximum argument for dyadic scales bounds every off-diagonal mean by $o_b(1)$. This gives absolute mean at most $1/2$ for either orientation function at $t^h$. In the paired case the probability of disagreement is at least $1/4$, so either original sign occurs with probability at least $1/8$.

Now take $H=T^{1/(2b)}$ and moment parameter $\lfloor X/(80b\log(2P))\rfloor$ in §5. The dyadic intervals meeting $q^b\in I$ have scale comparable to $T^{1/b}$. The period product is at most $H^{1/10}$ and the bound per twist is $\exp(-c'_b X/b)$ for some $c'_b>0$. Sum over $\le\exp(3c_b X/b)$ twists with $c_b$ sufficiently small, $O_b(1)$ choices of columns and boundedly many intervals. This proves the claim. For a prime base the proportion of exceptions among the eligible primes tends to zero by the prime number theorem. No estimate is asserted here for a prescribed base or an exponent growing with $T$.

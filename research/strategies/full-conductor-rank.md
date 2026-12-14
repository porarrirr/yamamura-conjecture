# Full conductor rank in strict third quarters

**Status.** Mathematical proof candidate for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870), [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871), pending independent review. No Lean formalization of this note, and no GRH hypothesis. The result is a density theorem and a simultaneous construction, **not** a proof for every prescribed root. It does not say that any particular root satisfying the residual condition exists.

This combines a rough-period construction in the spirit of [#829](https://github.com/porarrirr/yamamura-conjecture/blob/83f23073a0a779e4005d24ae62540c429ff21cf0/research/strategies/sublog-root-windows.md) with a multi-variable sign separation. Unlike the square-index subfamily in [#599](https://github.com/porarrirr/yamamura-conjecture/blob/14d37e2d078f1d3b375f951ccc39a2ecea5d3d2a/research/strategies/mixed-square-atom-rank.md), the rank below includes **every** nontrivial divisor of the same degree, including nonsquare and mixed indices.

For context, the two-layer prime-root density result and involution in [#308](https://github.com/porarrirr/yamamura-conjecture/blob/7de3665a2025b63cb6b455dcd7ca7a9ed7b66028/research/strategies/prime-square-actual-norm-rank-density.md) precede this argument. [#739](https://github.com/porarrirr/yamamura-conjecture/blob/91f72d07322d8c7a913579e9f6996b1a9682da17/research/strategies/band-two-full-packet-rank.md) treats variable prime powers and [#740](https://github.com/porarrirr/yamamura-conjecture/blob/21cfb8359140b9d8c1c67d7856f05631cffd9df9/research/strategies/arbitrary-core-wild-rank.md) a fixed core plus a variable prime. Here all $s$ primes vary, and the full-set statement concerns squarefree roots. We do not claim the prime-root rank conclusion alone as a new result.

## 1. Statements

Fix an integer $s\ge1$. For a large integer $k$ put
$$
 T=2^{k/2},\qquad X=\log T,\qquad
 \mathcal I=(\sqrt{3/2}\,T,\sqrt{7/4}\,T).
$$
Use natural logarithms. Let $m\in\mathcal I$ be a product of exactly $s$ distinct odd primes $q_i$. Order these primes $q_1<\cdots<q_s$ to count roots without multiplicity. Put $n=m^2$, $F_n=1+\sum_{j=1}^n x^j/j$, $L_n=\operatorname{lcm}(1,\ldots,n)$ and
$$
 H=\{0,1,2\}^s\setminus\{\mathbf0\},\quad t=3^s-1,\quad
 d_h=\prod_{i=1}^s q_i^{h_i},\quad
 R_h=\operatorname{Res}(\Phi_{d_h},L_n F_n)\in\mathbb Z\qquad(h\in H).
$$
When indexed by the divisor itself we also write $R_d$ for $R_h$ with $d=d_h$. There is an absolute fixed $A>2$ below; write $P=X^A$. A test prime is in $(P,2P]$ and has $2p^e<n<3p^e$ for some integer $e\ge1$. The primes selected below work throughout $\mathcal I$ with their respective exponents, independent of the choice of $m$.

**Theorem A (density).** As $k\to\infty$, all but a fraction $o_s(1)$ of these roots $m$ have the following property. Each nonempty subproduct of the $t$ integers $R_h$ is a nonzero unit of negative quadratic character at $\gg_s(\log X)^2$ distinct test primes. Consequently their classes are independent in $\mathbb Q^\times/\mathbb Q^{\times2}$. The full product is among the tested products. For $s=1$ one can replace $(\log X)^2$ by $X/\log X$ and the number of exceptions is $\ll T\exp(-c X/\log X)$ for some $c>0$.

**Theorem B (simultaneous construction).** Fix also an integer $J\ge3$. There exist $c,c'>0$ such that in each sufficiently large block the following hold simultaneously for one root of the stated kind. Set
$$
 B=c\sqrt{X\log X},\qquad Z=cX\log X,\qquad
 Y=cX(\log X)^2/\log\log X,\qquad l=\lfloor c' X/\log X\rfloor .
$$
Each $q_i$ is larger than $2P$. Write $b_r=\lfloor n/r^{\lfloor\log_r n\rfloor}\rfloor$.

1. Every individual $R_h$ is a square unit locally at every prime $r$ in the union of
   $r\le B$, $r\le Z$ with $b_r\le J$, and $r\le Y$ with $b_r\in\{2,3\}$.
2. At one set of $l$ test primes $p\equiv5\bmod8$, all $R_h$ are units and **every nonempty subproduct** is a nonsquare mod at least $l/10$ of these primes. In particular all $t$ columns are independent for this **same** $m$.
3. At another set of $l$ test primes $p\equiv3\bmod8$ one may independently prescribe **any** ordered pair of signs for $R_{(1,0,\ldots,0)}$ and $R_{(2,0,\ldots,0)}$ at each prime; every other $R_h$ has positive sign there. The sets of primes are chosen before these $2l$ bits, the root after them. For $s=1$ the pair consists of the two layers, not two separate degrees.

Theorem B only requires a logarithmic cost bound for the modulus enforcing part 1, given in §8. The simpler cutoffs $B=c\sqrt X,\ Z=Y=cX$ follow immediately by Chebyshev without §8's weighted estimates. Theorem A and the large-prime estimates do not need §8 at all. The theorem is deliberately restricted to squarefree $m$ of fixed length; constants and thresholds are not uniform in $s$.

## 2. Arithmetic transfer to the actual integers

For a test prime put $x_0=-2\bmod p$. At $2p^e<n<3p^e$ only denominators $p^e,2p^e$ survive reduction of $p^e F_n$, and $\lfloor\log_p n\rfloor=e$ since $p\ge5$. Thus, writing $U_p=L_n/p^e$ (a unit), we have
$$
 L_nF_n(x)\equiv U_p (x(x+2)/2)^{p^e}\pmod p.
$$
For each $d=d_h$ the first argument $\Phi_d$ is monic of even degree and has constant term 1. Evaluating the second argument on the primitive roots is valid even when it loses degree; equivalently it is the norm in the quotient by the monic polynomial. The monomial contributes 1 and the factor $x+2$ contributes $\Phi_d(-2)$ with positive sign. Consequently **for all $h$ at this same $p,e$**
$$
 R_h\equiv (U_p/2)^{\varphi(d)}\,\Phi_d(-2)^{p^e}\pmod p . \tag{1}
$$
The unknown scalar is a square unit; the sign computations below are therefore literal Legendre symbols of the integers $R_h$, not merely of a reduced model.

Write $\chi=\chi_p$. We ensure $x_0^{d_j}\ne1$ for every $j\in\{0,1,2\}^s$, including $d_{\mathbf0}=1$. By Möbius inversion,
$$
 \Phi_{d_h}(x_0)=\prod_{0\le j\le h}
       (1-x_0^{d_j})^{\mu(d_h/d_j)}. \tag{2}
$$
Here $j\le h$ is coordinatewise; the replacement of $x_0^{d_j}-1$ by $1-x_0^{d_j}$ adds no sign since $\sum_{e\mid d_h}\mu(e)=0$ for $d_h>1$. In bits (negative = 1), the map from the $t$ raw signs $\chi(1-x_0^{d_j})$, $j\ne\mathbf0$, to the $t$ signs $\chi(R_h)$ is **affine**: its constant comes from $j=\mathbf0$ and its linear part is triangular with every diagonal entry 1, in any linear extension of the divisor order. In particular a nonempty product of layer signs is a constant sign times a nonempty product of raw signs.

The product over all layers is $\operatorname{Res}(F_n',L_nF_n)$, where $F'_n=(x^n-1)/(x-1)$. It differs from $\operatorname{disc}(F_n)$ by the rational square $L_n^{n-1}/n$ since $n$ is an odd square. The full local sign in (1) is $\chi((1+2^n)/3)=\chi(3(1+2^n))$. A negative full sign gives the actual second-band witness. Nothing here turns a negative sign into odd valuation **at the testing prime**: the values there are units.

## 3. Supply of rough, long periods

We give the estimates to specify why the same large testing primes work in every block. Constants are fixed in the order indicated. For both progressions $p\equiv5,3\bmod8$ we will obtain
$$
 \gg P/\log^3 P \quad\text{test primes with}\quad
 D>\sqrt P\,\log^8 P,\qquad
 \text{every prime factor of }(p-1)_{\rm odd}>P^\theta,
 \tag{3}
$$
where $D$ is the **odd part of the order of $-2$** and $\theta>0$ is an absolute small constant.

### Sieve convention

For nonnegative weights with common model mass $W_0$, let the bad events have joint masses $W_0\prod_{\ell\mid d}g(\ell)+E_d$ for squarefree $d$ supported on the sieving primes $3\le\ell\le z$. Here $g(\ell)$ equals $1/\ell,2/\ell$ or $1/(\ell-1)$. Split into groups $(z^{2^{-j-1}},z^{2^{-j}}]$ for $j\ge0$, omitting empty groups. Mertens gives an absolute bound $C_0$ on each probability sum and a positive lower bound $c_0$ on its survival product $V_j=\prod(1-g(\ell))$, also for subcollections of the primes.

Let $U_j,L_j$ be the even and odd Bonferroni sums through orders $k_j=2(j+C_1)$ and $k_j-1$, respectively, and $I_j$ the actual survival indicator. As $0\le I_j\le U_j$ and $L_j\le I_j$, telescoping gives
$$
 \prod_jU_j-\sum_i(U_i-L_i)\prod_{j\ne i}U_j
 \le \prod_j I_j\le\prod_jU_j .
$$
In the independent model $\mathbb E(U_j-L_j)\le C_0^{k_j}/k_j!$. Fix the absolute integer $C_1$ so the sum of these upper bounds divided by $c_0$ is less than $1/4$. Group independence then bounds the two main terms between $(3/4)W_0\prod V_j$ and $2W_0\prod V_j$. All divisors used are $\le z^{C_*}$, $C_*=\sum_{j\ge0}k_j2^{-j}$; their coefficients are $O(1+\log\log z)$, since each group expansion chooses the distinct prime divisors without repetitions. The additive error is $\ll(1+\log\log z)\sum_{d\le z^{C_*}}|E_d|$. In particular no lower bound for simultaneous primality of two linear forms is being assumed.

Fix $0<\theta$ so small that $C_*\theta<1/20$, then take $A$ large enough that $\eta=1/A<\min(1/100,\theta/2)$. Thus $X=P^\eta$.

### Short-interval prime distribution

With $N_0=8T^2/5$, take the positive integers $e$ for which $(N_0/2.5)^{1/e}$ lies in $[1.2P,1.8P]$, and set
$$
 I_e=((N_0/2.51)^{1/e},(N_0/2.49)^{1/e}].
$$
There are $\asymp X/\log^2P$ such $e$ (subtract the endpoint quotients of logarithms); each interval has length $\asymp P\log P/X$ by the mean value theorem. All are in $(P,2P]$ and disjoint for large $P$, since the same $p$ cannot have two powers in this fixed narrow ratio. Their union $I$ has length $\asymp P/\log P$. For every $m\in\mathcal I$, $n/N_0\in(15/16,35/32)$, so every prime in $I$ has $2p^e<n<3p^e$.

Use [Perelli–Pintz–Salerno, pp. 529–530, (2) and Theorem](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf) with $x=2P$, $y=x^{1-\eta}$ and level exponent $1/10$; $1-\eta>3/5$ and $1/10<1-\eta-1/2$. Subdivide $I$ into $O(X/\log P)$ intervals of length at most $y$, with left endpoints in $[x/2,x]$. Their theorem takes maxima over endpoints and shorter lengths, so summing gives for any fixed $B_0>0$
$$
 \sum_{d\le 8P^{1/20}}\max_{(a,d)=1}
 \left|\sum_{\substack{p\in I\\p\equiv a\bmod d}}\log p
       -|I|/\varphi(d)\right|\ll_{B_0}P/\log^{B_0}P.
$$
Prime powers removed from the von Mangoldt sum cost $O(P^{1/2+1/20}\log^2P)$, using disjointness. The level $8P^{1/20}$ lies below the stated level even with its fixed logarithmic loss. Sieving odd primes $\ell\le z=P^\theta$ out of $p-1$ in each fixed class modulo 8 now uses one reduced class mod $8d$, density $1/\varphi(d)$ relative to $|I|/4$. The lower estimate above, Mertens and division by $\log(2P)$ give $\gg P/\log^3P$ primes.

### Discard short periods

Here $\operatorname{ord}_p(-2)=vD$ with $v=4$ for $p\equiv5\bmod8$ and $v=1$ for $p\equiv3\bmod8$, by the supplementary laws for $2,-1$. Those with $D\le U=\sqrt P/\log^4 P$ divide the product of $|(-2)^j-1|$ through $4U$ and number $O(P/\log^9P)$ by taking logs.

For $U<D\le V=\sqrt P\log^8P$ each possible $D$ is odd and $z$-rough. On any dyadic interval of size $H$ in this range the ordinary upper sieve above, with $g=1/\ell$ and errors $O(1)$, counts $O_\theta(H/\log P)$ such integers. Thus $\sum_D 1/D\ll_\theta\log\log P/\log P$. For each $D$ write $p=1+bDu$ with $b=4$ or $2$, the exact 2-part of $p-1$. The integer $u$ and $p$ both avoid odd prime divisors $\le z$. In each interval $I_e$ sieve $u$ for these two linear forms: every such $\ell$ gives two distinct exclusions since $(\ell,bD)=1$. The error for $d$ is $O(2^{\omega(d)})$. By the upper estimate with $g=2/\ell$ and $z^{C_*}<P^{1/20}$ this counts
$$
 \ll_\theta |I_e|/(D\log^2P)+O(P^{1/9})
$$
possibilities, since $2^{\omega(d)}\le d$. Summing the main terms over $D,e$ costs $O_\theta(P\log\log P/\log^4P)$ and the summed error is $O(V X P^{1/9})=o(P/\log^3P)$. This proves (3).

**Coprime selection.** Start with any positive modulus $M$ with $\log M=O(X)$. Greedily select $O(X/\log P)$ primes in the indicated classes with $D$ coprime to $M$ and to the earlier periods. At every step $\log(M\prod D)=O(X)$. A prohibited prime factor $r>P^\theta$ can remove at most $P/r+1$ candidates since $r\mid p-1$. Even $O(X)$ such factors remove $O(XP^{1-\theta})=o(P/\log^3P)$. The constants in the chosen number of primes may be any fixed constants. No coprimality of the even parts is required.

## 4. Local separation at a single prime

Fix a prime of (3) with $p\equiv5\bmod8$. Write $x_0=\zeta y$, where $\zeta$ has order 4 and $y$ has odd order $D$ in $\mathbb F_p^\times$. Thus $\chi(y)=1$, $\chi(\zeta)=-1$. Fix **any** odd residues of the $q_i$ modulo 4. Take $u_i$ independent uniform in $G=(\mathbb Z/D)^\times$, representing $q_i\bmod D$. Then
$$
 x_0^{d_h}=\zeta^{\epsilon_h}y^{L_h(\boldsymbol u)},\qquad
 L_h(\boldsymbol u)=\prod_i u_i^{h_i},\qquad \epsilon_h\in\{1,-1\}
$$
where $\epsilon_h$ is predetermined by the residues mod 4. These values cannot equal 1 because their 4-parts are nontrivial. In particular (2) is valid. The signs below are understood as functions of these residues, realized on actual primes in §§6–7.

We prove, uniformly for each nonempty set $S\subseteq H$ and the fixed residues mod 4,
$$
 \tfrac14-o_s(1)\ \le\
 \Pr\left(\prod_{h\in S}\chi(R_h)=-1\right)\
 \le\ \tfrac34+o_s(1). \tag{4}
$$
This is a bound on every nontrivial linear functional of the bit vector; it does **not** assert uniformity of the entire vector.

### Character estimates

Let $J_0=(p-1)/D$. Since $D$ is $P^\theta$-rough, $\omega(D)\le 2/\theta$ for large $P$, $|G|/D=1+O_\theta(P^{-\theta})$, and the number of square roots of any unit in $G$ is at most $2^{\omega(D)}$ by the cyclicity at each odd prime power.

Here is the exact cancellation fact used below. Suppose a list $\mathcal M$ of $O_s(1)$ positive integers, each $\le(\log\log P)^{O_s(1)}$, has its maximum exactly once. For $c=-1$, $c=\zeta$, or $c=1$,
$$
 \mathbb E_{w\bmod D}\chi\left(\prod_{M\in\mathcal M}(1-c\,y^{Mw})\right)
 \ll_s (\log\log P)^{O_s(1)}\sqrt p/D=o_s(1). \tag{5}
$$
Indeed the average can equivalently be taken over $z\in\mathbb F_p^\times$ replacing $y^w$ by $z^{J_0}$. If $M_0$ is maximal and $r$ is the order of $c$, the polynomial $1-c z^{J_0 M_0}$ has a primitive $rJ_0M_0$-th root in the algebraic closure: for $r=4$ choose the orientation giving $c^{-1}$ after the $J_0M_0$-th power. For $r=2,1$ the same assertion is immediate. All factors are separable since $p\nmid r J_0 M$; a smaller exponent cannot have this root, by its order. Thus the entire polynomial has a simple root and is not a constant times a square, even if some lower exponents repeat. The [Weil multiplicative-character bound, e.g. Theorem 3.7 here](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14) and deletion of zero give (5). Replacing the average over $w\bmod D$ by the average over $G$ costs $O_\theta(P^{-\theta})$.

We also have
$$
 \mathbb E_{t\in G}\chi\left(\prod_{M\in\mathcal M}(1-c\,y^{M^2t^2})\right)=o_s(1). \tag{6}
$$
Write $R=\lfloor\log\log P\rfloor$. The left side is unchanged by averaging the replacement $t\mapsto at$ for $1\le a\le R$ (all are units). With
$$
 A(w)=\mathbb E_{1\le a\le R}
        \chi\left(\prod_{M\in\mathcal M}(1-c\,y^{(Ma)^2w})\right),
$$
its squared modulus is at most
$2^{\omega(D)}(D/|G|)\mathbb E_{w\bmod D}|A(w)|^2$
by Cauchy–Schwarz and the fiber bound. The terms with the same multiplier cost $1/R$ in this second moment. For two different multipliers the combined list has its maximum exactly once, so (5) proves (6).

### A multiplicative-shift inequality

For a fixed list of nonzero pairwise nonproportional nonnegative integral vectors $h_0,\ldots,h_r$ with entries $\le2$, suppose $h_0$ has a coordinate equal to 1. For $j>0$ choose $\nu_j\in\mathbb Z^s$ with $h_j\cdot\nu_j=0$ and $d_j'=h_0\cdot\nu_j>0$ (choose a nonzero two-coordinate minor and orient the perpendicular vector). In this paragraph the $d_j'$ are small fixed integers, not conductor labels. For real functions $|g_j|\le1$ on $G$,
$$
 \left|\mathbb E_{\boldsymbol u\in G^s}\prod_{j=0}^r g_j(L_{h_j}(\boldsymbol u))\right|^{2^r}
 \le
 \mathbb E_{\boldsymbol a}\mathbb E_{t\in G}
 \prod_{\epsilon\in\{0,1\}^r}g_0(t M_\epsilon),
 \quad M_\epsilon=\prod_{j=1}^r a_{j,\epsilon_j}^{d_j'}, \tag{7}
$$
where each $a_{j,0},a_{j,1}$ is sampled independently from $1,\ldots,R$. For $r=0$ read the RHS with an absolute value.

To verify (7), translate $\boldsymbol u$ componentwise by $a^{\nu_1}$ with inverses in $G$ for negative entries and average over $a$. The $g_1$ term is unchanged. Apply Cauchy–Schwarz in $\boldsymbol u$, discarding this term, then expand the square to obtain two copies of all remaining factors. At stage $j$, all earlier shifts commute with $a^{\nu_j}$ and every copy of $g_j$ is unchanged. Average over the new $a$, apply Cauchy–Schwarz in both $\boldsymbol u$ and the previously introduced shifts, and expand the square. After all stages only the $g_0$ copies remain, and $L_{h_0}$ is uniform on $G$ because of its coordinate 1. This gives (7), with no assumption of independence between the original forms. Except on an event of probability $\le r/R$, no pair $a_{j,0},a_{j,1}$ ties, so the maximum $M_\epsilon$ is unique. The exponents in (5)–(6) allow all these products for fixed $s$.

### Applying the inequality

By (2) a sign product in (4) is a fixed sign times a product $F$ of a **nonempty** set of factors
$$
 f_h(\boldsymbol u)=\chi(1-\zeta^{\epsilon_h}y^{L_h(\boldsymbol u)}).
$$

* If all participating $h$ have only entries 0 and 2, replace each vector by $h/2$. These are distinct nonzero binary vectors and hence pairwise nonproportional. Each sign is $g(L_{h/2})$ with $g(t)=\chi(1-\zeta y^{t^2})$, because $d_h$ is an odd square. Apply (7) with (6); the exceptional tie event is negligible. Hence $\mathbb E F=o_s(1)$.
* Otherwise choose a coordinate $i$ with an entry 1 in some participating $h$. Let $\tau$ negate that one $u_i$ in $G$, **without** changing the independently fixed residues mod 4. In $F(\boldsymbol u)F(\tau\boldsymbol u)$ all terms with $h_i$ even square out. For every remaining term put $Y_0=y^{L_h(\boldsymbol u)}$ and $\xi=\zeta^{\epsilon_h}$. The identity
  $$
   (1-\xi Y_0)(1-\xi/Y_0)=-\xi(1+Y_0^2)/Y_0
  $$
  gives sign $-\chi(1+Y_0^2)$ since $\xi^2=-1$, $\chi(-1)=1$, $\chi(\xi)=-1$, $\chi(Y_0)=1$. The remaining vectors form a nonempty pairwise nonproportional family because all have coordinate $i$ equal to 1. Apply (7) and (5) with $c=-1$ and exponents $2M_\epsilon$. Thus $\mathbb E(F\cdot F\circ\tau)=o_s(1)$. The two signs differ with probability $1/2+o_s(1)$, and the two possible orders of disagreement have equal probability by involutivity. Each of $+1,-1$ therefore has probability at least $1/4-o_s(1)$.

This proves (4). The estimate operates on the entire affine transform (2), not just the pure layers or the diagonal product.

## 5. A separate two-bit prescription

For $p\equiv3\bmod8$ satisfying (3), take $x_0=y$ of odd order $D$. Require $q_j\equiv1\bmod D$ for $j>1$ and let $q_1\equiv u\in G$. No $x_0^{d_j}$ is 1. In (2), pairing terms differing by one power of any $q_j$ with $j>1$ shows that every conductor involving it contributes $\Phi_d(x_0)=1$. Only $q_1$ and $q_1^2$ can have negative layer signs. Their product has sign $\chi((1-y^{u^2})/(1-y))$, which takes both signs by (6) with $c=1$, $\mathcal M=(1)$. The substitution $u\mapsto-u$ does not change this product but reverses $\chi((1-y^u)/(1-y))$ since $\chi(-1)=-1$ and $\chi(y)=1$. Thus all four pairs occur, in fact with probabilities $1/4+o(1)$ as $u$ varies. This statement uses a *different* progression of test primes from §4.

## 6. From independent periods to density (Theorem A)

Select $l$ primes of the first progression by §3 with $M=4$, and put $Q=\prod_p D_p$. For fixed residues mod 4, take each row of $s$ unit residues independently and uniformly mod $D_p$. By (4), for any specified nonempty column product its indicators $Z_p$ of negative sign are independent between rows and have probabilities at least $1/5$ for large $T$. Consequently
$$
 \Pr\left(\sum Z_p<l/10\right)
 \le e^{l/10}\prod_p \mathbb E(e^{-Z_p})
 \le e^{l/10}\left(1-(1-e^{-1})/5\right)^l
 \le e^{-l/50}.
$$
A union bound over the $2^t-1$ nonempty subsets is valid since $s$ is fixed. CRT identifies this model with the uniform choices of units modulo $Q$ for each of the $s$ coordinates. Thus for each fixed mod-4 vector the total number of bad admissible residue vectors modulo $4Q$ is $\ll_s Q^s e^{-l/50}$. This is a count of residue vectors, not a claim of independence in the prime variables.

For $s\ge2$ take $l=\lceil(\log X)^2\rceil$ and $H_0=\exp((\log X)^4)$. Then $\log(4Q)=O_A((\log X)^3)$ and $4Q=o(H_0)$. Count first roots all of whose prime factors are at least $H_0$; in particular they are units modulo $Q$ and greater than $2P$. Use ordered-coordinate boxes $\prod_i[B_i,2B_i)$ with $B_i$ powers of two, retaining only boxes that meet the ordered tuples in question. Each has $H_0/2<B_i\le\sqrt{7/4}\,T$ and $\prod B_i\le\sqrt{7/4}\,T$. There are $O_s(X^s)$ such boxes. Dropping ordering, primality and product restrictions **within a retained box** only enlarges the upper bound: each residue vector has at most $\prod_i(1+B_i/(4Q))\ll_s\prod_i B_i/Q^s$ lifts since $4Q=o(H_0)$. No eligible tuple is omitted: its large prime coordinates are units and it lies in exactly one of the half-open boxes. Summing over the mod-4 choices and boxes bounds the number of exceptions in this part by
$$
 O_s(T X^s e^{-l/50})=o_s(T/X).
$$
For $s=1$, all primes in the root interval are of size comparable to $T$. Choose $l=\lfloor X/(4\log(2P))\rfloor$, so $Q\le T^{1/4}$. The same count with a bounded number of boxes gives $O(T\exp(-c X/\log X))$.

For $s\ge2$ the roots with a factor $<H_0$ are negligible. Order the factors, sum first over the smallest one below $H_0$ and the remaining $s-2$ smaller ones, and count the largest by Chebyshev. The latter is at least $T^{1/s}$, so for a product $a$ of the other factors the count is $\ll_s T/(aX)$ when the interval is nonempty. The total is
$$
 \ll_s (T/X)\,(1+\log\log H_0)(\log X)^{s-2}
 =o_s((T/X)(\log X)^{s-1})
$$
by Mertens. There are $\gg_s (T/X)(\log X)^{s-1}$ eligible roots: choose $s-1$ distinct odd primes below $T^{1/(3s)}$, product $a$, then apply the ordinary prime number theorem to $\mathcal I/a$. It gives $\gg_s T/(aX)$ uniformly, as $T/a\ge T^{2/3}$. The last prime is different from all earlier ones; the harmonic sum over the small primes with repetitions removed has size $\gg_s(\log X)^{s-1}$ since $\sum_p1/p^2<\infty$. Each root is counted at most $(s-1)!$ times in this lower bound, because the largest coordinate is forced and only the smaller ones can be permuted. Dividing the two exception bounds by this lower bound for **all** eligible roots, the exceptional fraction for $s\ge2$ is
$$
 O_s\left(\frac{1+\log\log X}{\log X}
    +\frac{X^{s+1}\exp(-(\log X)^2/50)}{(\log X)^{s-1}}\right)=o_s(1).
$$
This proves Theorem A. No prime theorem for a huge common arithmetic progression is needed for this count.

## 7. CRT in one cell (Theorem B)

Divide $\mathcal I$ by cuts at the points $w$ where $w^2=j r^a$ for primes $r\le Y$, $1\le j\le r$, $a\ge0$ integral. The squared endpoint ratio is $7/6<2$, so for each $r,j$ at most one $a$ occurs. Among $O(Y^2)$ cells choose an open one of length $\gg T/Y^2$. All required leading digits and their exponents are constant on this cell, and the large-prime tests of §3 hold throughout. At its midpoint define the modulus $M$ of §8; it includes 4 and, for any prescribed $\epsilon_0>0$, has $\log M\le\epsilon_0 X$ if $c$ is sufficiently small.

Select two lists of $l=\lfloor c'X/\log X\rfloor$ primes by §3, requiring **all** odd periods in both lists to be pairwise coprime and coprime to $M$. Fix $q_i\equiv1\bmod M$ for all $i$. At the first list, independently choose the residues as in §6 with the orientations $q_i\equiv1\bmod4$. By the same union bound some single choice of all residue vectors makes each nonempty product negative on at least $l/10$ rows. These are simultaneous columns: no root is changed when evaluating another product. At the second list prescribe the desired $2l$ signs arbitrarily using §5. CRT yields one reduced class for each $q_i$ modulo the **same**
$$
 Q_*=M\prod_{p\text{ in either list}}D_p,\qquad
 \log Q_*\le\epsilon_0 X+2l\log(2P).
$$
In particular $\log Q_*\le(\epsilon_0+3Ac')X$ for large $T$.

Map the chosen cell by $w\mapsto w^{1/s}$. Its image has length $\gg_s T^{1/s}/Y^2$ and consists of numbers comparable to $T^{1/s}$. Choose $s$ disjoint intervals ordered from left to right $(x_i-h_i,x_i]$ inside it with $h_i\asymp_s T^{1/s}/Y^2$. We justify a prime in the prescribed class in each interval, including potentially exceptional moduli. Use [Thorner–Zaman, Theorem 1.1, (1.2), (1.7)–(1.8)](https://arxiv.org/pdf/2108.10878) with $\epsilon=1/100$. Take $\delta_1=1/100$ and $0<\delta_2<1/100$ sufficiently small. Choosing $\epsilon_0,c'$ small in that order ensures $Q_*\le x_i^{\delta_2}$ since $\log x_i=X/s+O_s(1)$. Then $h_i\ge x_i^{1-\delta_1}$ and $\lambda\gg Q_*^{-1/2}$ in their notation. Thus
$$
 \lambda h_i/\varphi(Q_*)\ge x_i^{32/37+\epsilon}
$$
eventually, since $\delta_1+\tfrac32\delta_2<1-32/37-\epsilon$. To ensure positivity of the relative estimate rather than only bounded error, their exponent's denominator is
$$
 \log Q_*+(\log(x_i/h_i))^{2/3}(\log^+\log(x_i/h_i))^{1/3}
       +(\log x_i)^{2/5}(\log\log x_i)^{1/5}
 \le 2\delta_2\log x_i
$$
for large $T$ since $x_i/h_i=O_s(Y^2)$. Choose $\delta_2$ before $\epsilon_0,c,c'$ so that $C_\epsilon\exp(-c_1(\epsilon)/(2\delta_2))<1/2$ with their fixed implied and exponential constants. This gives positive mass even in the exceptional-zero case.

In full, the constants $A,\theta$ of §3 are fixed; then choose $\delta_2$ as above, $\epsilon_0$ small enough that $\epsilon_0<\delta_2/(4s)$, $c$ so §8 costs $\le\epsilon_0X$, and $c'$ with $3Ac'<\delta_2/(4s)$. Only now take $k$ sufficiently large, so also $(2^t-1)e^{-l/50}<1$. For this $k$, the order is: cell, $M$, the two lists and all their mutually coprime odd periods, the chosen residues including prescribed bits, then the $s$ primes.

Taking these $s$ primes, disjointness makes them distinct, each is $>2P$, and their geometric mean stays in the image interval. Therefore their product $m$ belongs to the original cell. It is exactly squarefree with these $s$ prime factors, and (1)–(2) realize the chosen rows on its actual $t$ integer norms. The number of negative signs for each nonempty product implies independence even over rational square classes: a nonzero rational square which is a unit modulo an odd prime has positive sign. This also distinguishes at least $2^{2l}$ choices of the ordered factor tuple by part 3.

## 8. Small-prime modulus and local silence

We include the weighted CRT details so that the stronger cutoffs in Theorem B do not depend on an unchecked distribution assertion for small-prime digits. In this section $N$ is the square of the cell midpoint, and $b=b_r$ is computed from $N$; the same $b$ applies to the final $n$.

For each odd prime $r$ in the first two groups of Theorem B, factor the monic polynomial
$$
 K_{b,r}(x)=b\sum_{j=1}^b x^{j-1}/j
 \quad\text{over }\mathbb F_r,\qquad 1\le b<r .
$$
Take $M$ to be the least common multiple of 4 and all the following data:

* For these primes $r$ include $r$, $r-1$ and $r^{\deg f}-1$ for every distinct irreducible factor $f$ of $K_{b,r}$, **including degree one**.
* For $Z<r\le Y$ with $b=2$ or 3 include $r^2-1$.

The logarithmic cost at a first- or second-group prime is $\le(b+1)\log r$ by the sum of degrees. This alone gives the simpler cutoffs from §1 by Chebyshev.

### Weighted cost

For dyadic scales $X^{1/3}\le L\le X^2$ and integers $r\in(L,2L]$ group the leading digits into dyadic bins $H\le b<2H$. In such a bin $0\le\log(N/H)-e_r\log r<\log 2$. Use a nonnegative smooth function $\psi$ supported in $(-1,1)$ and at least 1 on $[-\log2,\log2]$. Then
$$
 W(y)=\sum_{j\in\mathbb Z}\psi((\log(N/H)/\log y-j)\log L)
$$
majorizes the bin on $(L,2L]$. With $\beta=\int\psi/\log L$ there is an absolute $\sigma>0$ such that uniformly for $d\le L^{1/20}$,
$$
 \sum_{\substack{L<y\le2L\\y\equiv a\bmod d}}W(y)
 =\beta L/d+O(L^{1-\sigma}/d). \tag{8}
$$

Here are details. The Fourier coefficients of the periodic bump in its phase variable are $O_B((1+|h|/\log L)^{-B}/\log L)$, by integration by parts. Their absolute sum is bounded and their tail past $|h|=L^{1/100}$ is $O(L^{-10})$ for sufficiently large fixed $B$. At a remaining nonzero frequency write $y=a+dj$, $M_0=L/d$. The absolute fourth derivative in $j$ of $h\log(N/H)/\log(a+dj)$ is comparable to $U M_0^{-4}$, where
$$
 U=|h|\log(N/H)/(\log L)^2,\qquad L^{.48}\le U\le L^{3.02}.
$$
Indeed $\log(N/H)=2X+O(\log X)$ and the fourth derivative of $1/\log y$ is $y^{-4}(6/\log^2y+O(1/\log^3y))$. So $M_0^{.1}\le U\le M_0^{4-.1}$ and the ambient derivative bound below gives a fixed power saving. The zero-frequency endpoint error is $O(\beta)$. This proves (8).

For the derivative bound let $|g^{(j)}|\asymp U M_0^{-j}$ with continuous derivatives on an interval of length $O(M_0)$, $j\ge2$ fixed, $M_0^\alpha\le U\le M_0^{j-\alpha}$, $0<\alpha<1/2$. Then the sum of $\exp(2\pi i g(v))$ on integer points is $O(M_0^{1-\rho})$ for fixed $\rho>0$, also on all subintervals. For $j=2$ write $\lambda=U/M_0^2$. The monotone derivative crosses $O(1+M_0\lambda)$ integer neighborhoods of radius $\sqrt\lambda$. Each neighborhood costs $O(1+\lambda^{-1/2})$ points by the lower derivative bound; each complementary interval costs $O(\lambda^{-1/2})$ by the first-derivative estimate. For the latter, discard at most two boundary points and telescope consecutive exponentials using $(1-e^{2\pi i(g(v+1)-g(v))})^{-1}$: the increments are monotone between two consecutive integers away from both by $\sqrt\lambda$, so the reciprocal has endpoint size and total variation $O(1/\sqrt\lambda)$ (integrate the bound by a constant times inverse squared distance). This gives $O(\sqrt U+M_0/\sqrt U)$. For the inductive step $j\ge3$ write $U=M_0^u$, take $R_0=\lfloor M_0^{\max(1-u/2,\alpha/4)}\rfloor$, and use the shift inequality
$$
 |S|^2\ll M_0^2/R_0+(M_0/R_0)\sum_{v=1}^{R_0}|S_v|
$$
by Cauchy–Schwarz on the sum of $R_0$ translates of the zero-extended sequence, expanding the square. For $v<R_0M_0^{-\alpha/8}$ use the trivial bound. Else the differenced phase has $(j-1)$st derivative comparable to $(Uv/M_0)M_0^{-(j-1)}$ by the mean value theorem. The parameter $Uv/M_0$ lies in $[M_0^{\alpha/4},M_0^{j-1-\alpha/4}]$ for large $M_0$. Apply induction on the overlap. All bounds use the ambient length, even on shorter intervals.

The upper sieve of §3 with $z=L^\kappa$ for sufficiently small fixed $\kappa>0$ now gives
$$
 \#\{r\text{ prime in bin}\}\ll L/\log^2 L,\qquad
 \#\{r\text{ prime in bin}:r=a v\pm1,\ v\text{ prime}\}
 \ll \frac{L}{a\log^3 L}
       \prod_{\substack{\ell\mid a\\\ell>2}}(1-2/\ell)^{-1},
 \quad 1\le a\le\log^3 L . \tag{9}
$$
For the first, sieve $y$ with weight $W(y)$ and density $1/\ell$. For the second, sieve $v$ with weight $W(av\pm1)$, omitting primes dividing $a$, density $2/\ell$ for divisors of $v(av\pm1)$. For a squarefree $d$ this uses $2^{\omega(d)}$ classes modulo $ad$ in $y$, with main mass $\beta L/a$ before the sieve. Choose $C_*\kappa<\min(1/40,\sigma/2)$ so $ad\le L^{1/20}$ and the errors from (8) are a power saving after summation, even using $2^{\omega(d)}\le d$. Prime candidates are larger than the sieve cutoff. Mertens yields (9). Write $g_*(a)$ for the product there, taken over *prime* divisors. Expansion over squarefree divisors gives
$$
 \sum_{a\le A_0}g_*(a)/a\le(1+\log A_0)
 \prod_{\ell>2\text{ prime}}\left(1+\frac{2}{\ell(\ell-2)}\right)
 \ll 1+\log A_0.
$$

For primes up to $B$, sum the first bound in (9) over dyadic digit bins with weights $O(H\log L)$; this costs $O(L^2/\log L)$ per scale. Up to $Z$ for $b\le J$ the cost is $O_J(L/\log L)$. Scales below $X^{1/3}$ cost $O(X^{2/3}\log X)$ trivially. For the last group let $V_0$ denote the lcm of $r\pm1$ for its primes. The lcm of $r^2-1$ divides $2V_0$ since $\gcd(r-1,r+1)=2$. Levels of prime powers with exponent $\ge2$ contribute $O(\sqrt Y\log Y)$; first levels of primes $\le Y/\log^2 Y$ cost $O(Y/\log^2Y)$ by Chebyshev. Every larger prime factor $v$ satisfies $r=av\pm1$, $a\le2\log^2Y$, so $r\ge Y/\log^2Y-1$ and $a\le\log^3L$ for the pertinent scales. Apply (9) with $H=2$, sum over $a$ and both signs, charge $\log(Y+1)$ for each occurrence of $v$ and sum the dyadic scales. This gives $O(Y\log\log Y/\log^2Y)$. Thus
$$
 \log M\ll_J X^{2/3}\log X+B^2/\log B+Z/\log Z+
                     Y\log\log Y/\log^2Y
 \ll_J(c^2+c+o(1))X ,
$$
as needed in §7.

### Silence of each individual norm

For any listed odd $r$, write $e_r=\lfloor\log_r n\rfloor$. Exactly the terms with index $j r^{e_r}$, $1\le j\le b$, survive in $r^{e_r}F_n\bmod r$, giving $(xK_{b,r}(x)/b)^{r^{e_r}}$. The scalar $L_n/r^{e_r}$ is a unit and every $q_i\equiv1\bmod r-1$, so $\varphi(d)$ is divisible by $r-1$ for each $1<d\mid n$. All scalar contributions to $R_d$ are therefore 1 mod $r$, and the monomial contributes 1. For every root $\alpha\ne1$ of $K_{b,r}$ the order divides $M$ and every $h\mid d$ is 1 mod that order. Thus $\Phi_d(\alpha)=1$ by the Möbius formula, with all denominators nonzero; zero is not a root of $K_{b,r}$. For $\alpha=1$ the factor $\Phi_d(1)$ is 1 unless $d$ is a prime power, when it equals its base $q_i\equiv1\bmod r$ in the first two groups. In the third group $r>Z>11$, the evaluations $K_2(1)=3,\ K_3(1)=11/2$ exclude this case. Multiplicities of roots do not matter. Hence each $R_d\equiv1\bmod r$ and is a square unit by Hensel.

At 2 let $W_0=2^{k-2}$, so $6W_0<n<7W_0$. In an unramified extension containing the primitive $d$th roots $\xi$, put $z=\xi^{W_0}$. In $2^kF_n\bmod8$ only the coefficients at $jW_0$, $1\le j\le6$, survive, with residues $4,2,4,1,4,6$ respectively. Divide the value by $z^4$:
$$
 U(z)=1+2(z^{-2}-z^2)+4(z^{-3}+z^{-1}+z)\pmod8,\qquad
 U(z)U(z^{-1})=1+4(z^3+z^{-3}+z^4+z^{-4})\pmod8 .
$$
Inverse pairing cancels the monomials. The sum of the brackets over pairs is $2\mu(d)$ as powering by $3W_0,4W_0$ permutes the primitive roots (all $q_i>3$). The product is 1 mod 8, as is the even power $(L_n/2^k)^{\varphi(d)}$. Hence every $R_d$ is a square unit at 2. Thus the individual congruences are $R_d\equiv1\bmod8$ at 2 and $R_d\equiv1\bmod r$ at the listed odd primes, separately for every $1<d\mid n$. In particular the full discriminant is locally square there, but its valuation need not be zero because the square scalar $n/L_n^{n-1}$ is not asserted to be a unit. This completes the proposed proof.

## 9. Exact finite checks and boundaries

Run **python3 Yamamura/Research/check_full_conductor_rank.py** with Python 3.12.16, standard library. No Internet or external CAS is used. This is one finite control at $k=4096$, $s=2$, $B=11,\ Z=47,\ J=5,\ Y=151$, not a numerical assertion about the asymptotic constants. The primes for this example are chosen individually, not claimed to inhabit a common large-$P$ dyadic interval. The script uses the stronger fixed small modulus with every degree $1,\dots,b_r-1$ instead of just the occurring irreducible degrees.

~~~
basis 8 modulus bits 742 rows [112, 139, 29, 249, 146, 123, 79, 140, 0, 4, 32, 36]
digits 617 dyadic 4096 silent [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 2), (19, 3), (29, 2), (37, 4), (53, 2), (101, 3), (109, 3), (127, 2), (137, 2)]
rank 8 paired [(1187, 0), (4787, 4), (18443, 32), (28219, 36)]
orientations 1069 [(256, 3696, 7744), (256, 3696, 7744), (256, 3696, 7744), (256, 3696, 7744)]
orientations 4909 [(256, 75888, 166464), (256, 75888, 166464), (256, 75888, 166464), (256, 75888, 166464)]
orientations 10061 [(256, 115460, 252004), (256, 115460, 252004), (256, 115460, 252004), (256, 115460, 252004)]
~~~

The two factors $q,r$ are certified prime: each $v$ satisfies $v<2^{1100}$, $2^{550}\mid v-1$ and $157^{(v-1)/2}\equiv-1\bmod v$. Every prime divisor of $v$ is odd and the order of 157 at it divides $v-1$ but not $(v-1)/2$. Therefore each prime divisor is 1 mod $2^{550}$ and exceeds $\sqrt v$.

The resulting root $qr$ has 617 digits. Its eight columns are ordered by exponent pairs $(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)$, least significant bit first. The first eight masks in the output correspond in order to primes
$1069,4909,10061,28229,39829,43133,44909,46757$.
The masks have full binary rank 8 and all 255 nonempty products have a negative sign at one or more of those primes. At the remaining four primes the two marked pure layers realize each of the four sign pairs once, with every other sign positive. The script checks both (2) and an independent recursion by division of $x^d-1$ by proper cyclotomic factors at $x=-2$; the full signs also agree with the direct $3(1+2^n)$ check. The translation to signs of $R_h$ uses (1); the gigantic integer determinants are **not** constructed. The small-prime list is $(r,b_r)$ for every selected odd prime, with the congruences of §8 and its 2-adic hypotheses checked.

Finally, the three orientation lines concern the **residue model only**, not additional actual roots. For each of the four mod-4 vectors they enumerate all unit pairs mod the odd order $D$ and report (number of occupied raw sign vectors, minimum count of either sign over the 255 nontrivial products, total pairs). Absolute biases are unchanged by the invertible affine map (2). Full occupation in these examples is not used or claimed in general.

Theorems A and B do **not** bound the rank of every given root in the residual set. In fact the roots whose full product is detected at one of these primes fail its defining Band-2 silence premise. Repeated prime factors of $m$, unbounded $s$, and exceptional prescribed roots require further arguments.

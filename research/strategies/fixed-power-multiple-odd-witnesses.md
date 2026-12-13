# Prescribed rational parity patterns on a fixed odd-power tower

Refs [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871). Compare [#702](https://github.com/porarrirr/yamamura-conjecture/pull/702) for six-exponentials pruning and local character tests and [#801](https://github.com/porarrirr/yamamura-conjecture/pull/801) for exact second digits. Here the witnesses are actual odd **rational** valuations, simultaneously at prescribed named primes on a single fixed-base tower.

**Theorem.** Fix any odd integer $B>1$, a positive integer $R$, and a finite forbidden set of primes. There exist distinct primes $p_1,\ldots,p_R$ outside that set, none dividing $B$, such that for every $\varepsilon\in\{0,1\}^R$ the set of positive integers $a$ for which $n=B^{2a}$ is in strict Q3 and
$$
v_{p_i}\!\left(\prod_{z^n=1,\ z\ne1} L_n F_n(z)\right)=\varepsilon_i
\quad(1\le i\le R)
$$
has positive natural density and bounded gaps. In particular all $R$ odd valuations occur simultaneously for infinitely many exponents, without changing the base or adding a multiplier. This does not assert that any given exponent, in particular $a=1$, belongs to one of the witness classes.

## A private witness window for each candidate

Fix one odd prime $q\mid B$. For each $j\ge2$ choose a prime $p_j\ne q$ dividing
$$C_j=(2^{q^j}+1)/(2^{q^{j-1}}+1).$$
Such a prime exists: if $q>3$ the numerator is $3\bmod q$; if $q=3$, binomial lifting gives valuation one in $C_j$ and $C_j>3$. The geometric sum defining $C_j$ shows that at any such prime $\operatorname{ord}_{p_j}(-2)=q^j$ (if the order divided $q^{j-1}$ the sum would be $q\bmod p_j$). Thus these are distinct; discard the forbidden primes and primes dividing $B$.

For each candidate $p$ let $\alpha_p=2\log B/\log p$ and $e=\lfloor a\alpha_p\rfloor$. With $\{a\alpha_p\}\in(0,\log_p2)$, the normalized polynomial $p^eF_n$ reduces to the leading monomial, giving no $p$-valuation. To force valuation one, take one of the open windows
$$I_p(c)=(\log_p(2+c/p),\log_p(2+(c+1)/p)),\qquad c=0,1.$$
For sufficiently large $a$, $q^j\mid n$ and $e\ge2$. On either window $\lfloor n/p^{e-1}\rfloor=2p+c$; the reduction of $p^eF_n$ is $H_2(X^{p^e})=X^{p^e}+X^{2p^e}/2$. Its only nonzero singular residue is $-2$, a genuine $n$-th root of order $q^j$. The $n$-th roots reduce distinctly because $p\nmid n$. At its Teichmüller lift $x$, the value modulo $p^2$ is computed by the two highest denominator strips, and its divided digit for $c=1$ differs from that for $c=0$ by $x^{2p+1}/(2p+1)\equiv-8\bmod p$. At least one window thus gives exactly one contact of depth one. Fix that window for $\varepsilon_i=1$ and the monomial window for $\varepsilon_i=0$. Multiplication by $L_n/p^e$ is a unit.

## Simultaneous windows without a logarithm-independence conjecture

For a fixed candidate $p_i$ there is at most one other prime $p_j$ for which $1,\alpha_{p_i},\alpha_{p_j}$ are rationally dependent. Otherwise set $x_1=1$, $x_2=2\log B/\log p_i$, and $y_1=\log p_i,y_2=\log p_j,y_3=\log p_{j'}$ for two dependent candidates. The $x$'s and the $y$'s are separately rationally independent. Each $\exp(x_2 y_l)$ is algebraic by the dependence after multiplying by $\log p_l$, as are the first-row exponentials. This contradicts the [Six Exponentials Theorem](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/DION2005proceedings.pdf#page=4), Theorem 2.1. Greedily retain an infinite set of candidates pairwise independent with 1; compare the pruning in #702.

Include the dyadic coordinate $\alpha_2=2\log_2B$ with open window $(\log_2(3/2),\log_2(7/4))$. Suppose finitely many primes have been chosen and all their binary cylinders intersect the orbit closure with positive Haar measure. For each cylinder choose a nonnegative continuous bump on the old orbit closure $K$, supported there, with positive mean $\mu$. Approximate it uniformly within $\mu/4$ by a finite trigonometric polynomial on $K$. For each nontrivial character in these finitely many approximations, its frequency on the old generator is some $\theta\ne0\bmod1$. Among the remaining pairwise-pruned candidates exclude those with $\theta=k\alpha_p\bmod1$ for a nonzero integer $k$; at most one candidate is excluded per frequency.

For an allowed candidate, enlarge to the orbit closure $K'$ with this new circle coordinate. Haar projects to Haar on $K$ and on the new circle. Each selected nontrivial old character integrates to zero against every continuous function of the new coordinate: this holds first for individual Fourier modes by absence of resonance, then by uniform approximation. Thus the polynomial approximation and any new nonnegative bump integrate like independent factors. The error is bounded by $\mu/4$ times the mean of the new bump, so the true product has positive mean even if the new interval is very short. For each old pattern take either of the two new bumps. Both integrals are positive. This proves the induction for all binary patterns at once.

The orbit is equidistributed for Haar on its closure by the character criterion; every interval boundary here has measure zero since its marginal is a circle with irrational rotation. Thus each pattern has positive natural density. Equivalently the occurrence set has bounded gaps by a finite translate cover of the compact closure for any nonempty open cylinder. Removing a finite initial segment ensures all the stipulated order and leading-exponent conditions.

The theorem uses exact first digits and a transcendence theorem, not a probabilistic independence assumption. The chosen primes depend on the count requested. This is not a uniform proof for a prescribed residual degree. Lean formalization not run.

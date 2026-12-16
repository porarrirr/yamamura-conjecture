# Separating all small odd conductors at a prescribed degree

[Issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871), graph node `small-conductor-separation`. The local algebra is formalized. The asymptotic assertions below are paper arguments. The index set is allowed to contain mixed, squarefree and nonsquarefree integers simultaneously.

## 1. Pointwise claim

Write $F_n=1+\sum_{i=1}^n X^i/i$, $L_n=\operatorname{lcm}(1,\dots,n)$,
$R_b(n)=\operatorname{Res}(\Phi_b,L_n F_n)$. For every fixed $0<\epsilon<1$, every sufficiently large $n$, and every nonempty subset $S$ of
$$
  \mathcal D_n=\{b>1:\ b\text{ odd},\ \varphi(b)\le (2-\epsilon)\log_2\log n\},
$$
the positive integer $\prod_{b\in S}R_b(n)$ is nonsquare. In particular **every fixed finite set** of nontrivial odd conductors is eventually independent in rational squareclasses. No average over $n$ is used. The relevant subset for the discriminant is $b\mid n$.

There is an absolute $c>0$ such that the squarefree part of each of these products exceeds $n^c$. Under RH and Dirichlet GRH one may instead take
$$
 \varphi(b)\le (2/5-\epsilon)\log_2 n\quad (0<\epsilon<2/5),
 \qquad \text{squarefree part}>\exp(c\sqrt n)
$$
for some absolute $c>0$. The conditional assertions do not enter the unconditional argument.

[PR #284](https://github.com/porarrirr/yamamura-conjecture/pull/284) treats prime powers. [#290](https://github.com/porarrirr/yamamura-conjecture/pull/290), [#348](https://github.com/porarrirr/yamamura-conjecture/pull/348) and [#599](https://github.com/porarrirr/yamamura-conjecture/pull/599) give mixed cases or transfers requiring suitable auxiliary squareclasses. The new step is to choose the leading digit **after** selecting a primitive divisor. Even an even valuation of $\Phi_d(-2)$ suffices. The price for dispensing with all primitive parity assumptions is a shorter guaranteed range. For eligible indices the earlier Band 2 bounds can be much wider. [#922](https://github.com/porarrirr/yamamura-conjecture/pull/922) concerns rank in characteristic zero.

## 2. A private odd valuation from two adjacent digits

Put $H_j=\sum_{i=1}^j X^i/i$. For each odd $d>1$ we construct an integer multiple $G$ of $H_j$ and a prime $p$ such that
$$
 B_b=\operatorname{Res}(\Phi_b,G),\qquad
 v_p(B_d)\text{ is odd},\qquad p\nmid B_b\quad(1<b<d,\ b\text{ odd}). \tag{1}
$$
The choices are made once per $d$. In particular they do not depend on which earlier columns occur in a product.

For $d=3$ use $G=2H_2=X(X+2)$ and $p=3$, giving $B_3=3$. Otherwise [Bang–Zsigmondy, e.g. Theorem 2.2 here](https://doi.org/10.1017/prm.2020.6) gives a prime $p$ with $\operatorname{ord}_p(2)=2d$, since $2d>6$. Thus $p\ge 2d+1$ and $-2$ has order $d$ modulo $p$. If $v_p(\Phi_d(-2))$ is odd, $G=2H_2$ works again because $B_b=\Phi_b(-2)$ for odd $b>1$.

In all other cases use $G=L_{2p+1}H_j$ with $j=2p$ or $2p+1$. Modulo $p$ both polynomials are nonzero scalar multiples of $(X(X+2))^p$, as only indices $p,2p$ survive. The reduction of $\Phi_d$ has one common root $-2$, simple in $\Phi_d$, while all smaller nontrivial conductors are coprime to this reduction of $G$. For a lift $x$ of that root modulo $p^2$, the two values differ by
$$
       \frac{L_{2p+1}}{2p+1}x^{2p+1},
$$
of valuation exactly one. Both values vanish modulo $p$, so one has depth one. This puts exactly one factor $p$ in its resultant. Indeed lift the simple root of $\Phi_d$ to $x$ modulo $p^2$ and replace $\Phi_d$ by $\Phi_d-\Phi_d(x)$ without changing the resultant modulo $p^2$. Divide out $X-x$. The complementary factor has neither $-2$ nor 0 as a root modulo $p$, so its resultant is a unit. This proves (1). There is no need to assume that other roots split.

The choice has a fast test. For $Q_a=(a^{p-1}-1)/p$, one has
$$
 pH_{2p}(-2)\equiv 3pQ_3\bmod p^2.
$$
The terms $p,2p$ contribute $2pQ_2$ together. For the others pair $i$ and $p+i$ for $1\le i<p$ and use $pH_{p-1}(X)\equiv1-X^p-(1-X)^p\bmod p^2$ from the binomial coefficients. This gives $-(2pQ_2-3pQ_3)$. The derivative of $pH_{2p}$ vanishes modulo $p$, so evaluation at $-2$ is enough. The second choice is needed in this two-digit test exactly when $3^{p-1}\equiv1\bmod p^2$. For example $d=5,p=11$ forces $j=23$ if using this pair, even though $j=2$ works separately.

**Size.** In the remaining case $p^2\mid\Phi_d(-2)$, so
$$
 j\le 2p+1\ll 2^{\varphi(d)/2}.
$$
Here $\log|\Phi_d(-2)|=\varphi(d)\log2+O(1)$ by Möbius inversion, since $\sum_{k\ge1}|\log|1-(-2)^{-k}||$ converges. The same digit bound holds in the $j=2$ cases. In what follows $d\ll\varphi(d)^2$ (multiply $\varphi(\ell^a)\ge\sqrt{\ell^a}$ at each odd prime). For odd $1<b\le d$ the $B_b$ in (1) are nonzero, hence positive by conjugate pairing. Evaluating at roots of unity, using $\log L_{2p+1}=O(p)$ in the adjacent case and the fixed polynomial in the other case, gives
$$
  \log\prod_{1<b\le d,\ b\ {\rm odd}}B_b \ll j d^2.             \tag{2}
$$

## 3. Transfer to the actual integer resultants

If $r$ is a prime, $e\ge1$, $r^e\le n<r^{e+1}$, and $j=\lfloor n/r^e\rfloor$, then
$$
 L_nF_n\equiv (L_n/r^e)\,H_j(X)^{r^e}\pmod r.
$$
Only multiples of $r^e$ occur, and the prefactor is a unit. Since $\Phi_b$ is monic, the drop in the right degree has no effect on its resultant. Frobenius fixes the scalar resultant. Both clearing factors occur to the even power $\varphi(b)$, so for $r$ larger than the indices used to clear $H_j$ we obtain
$$
 \left(\frac{R_b(n)}{r}\right)=\left(\frac{B_b}{r}\right).
 \tag{3}
$$
This includes zeros. In particular the auxiliary prime $p$ and the character test prime $r$ play different roles.

For the unconditional range of §1, (2) implies $jd^2=o(\log n)$ uniformly. Choose $r$ in
$$
      n/(j+1)<r\le n/j,
$$
so $e=1$ and $r>j+1$ for large $n$. Prescribe $r\equiv1\bmod8$, a quadratic nonresidue at $p$, and $1$ at every other odd prime in the product in (2). The modulus is $n^{o(1)}$. This is a reduced class by CRT. Existence follows from [Thorner–Zaman, Theorem 1.1, (1.7)–(1.8)](https://arxiv.org/pdf/2108.10878): with $x=n/j$ the length is $x/(j+1)=x^{1-o(1)}$ and the modulus is $x^{o(1)}$. The relative error tends to zero even with an exceptional character. By reciprocity the row is positive on all earlier odd columns and negative on $d$. For $d=\max S$ this proves nonsquareness. This construction also shows each actual factor is nonzero and thus positive, since its primitive roots pair by conjugation.

For the squarefree part $D>1$ of any such product, every prime $n/2<r<n$ gives positive sign by (3) with $H_1=X$. If $D\le n^c$ the nonprincipal quadratic character belonging to $D$ has modulus at most $4n^c$. Choose a reduced class with negative sign. The same theorem on this fixed relative interval gives a prime in that class for sufficiently small absolute $c>0$: fix a small admissible error parameter in that theorem independently of $\epsilon$ above, take $\delta_1=c$, $\delta_2=2c$ within (1.8), and take $c$ small enough that the relative error in Theorem 1.1 is below $1/2$ (the exponent there is bounded above by $-c_1/(2c)$ for sufficiently large $n$). This is impossible. Thus $D>n^c$.

## 4. Conditional enlargement

Here assume RH and GRH for primitive quadratic Dirichlet characters. For a nonempty $S$ take $d=\max S$, and let $B=\prod_{b\in S}B_b$. Its primitive quadratic character has conductor $Q\le4B$. This time it suffices to find a negative prime for the **one** product, outside the divisors of $B$.

For clarity, the smoothed estimate used here is
$$
 \sum_{k\ge1}\Lambda(k)\chi(k) w((x-k)/h)
   =\delta_\chi h\int w + O_w(\sqrt x\log(2Qx)),             \tag{4}
$$
for fixed nonnegative, nonzero $w\in C_c^\infty((0,1))$, $1\le h\le x/2$, and the primitive quadratic character or the zeta case ($Q=1$). Only the latter has $\delta_\chi=1$. This is the usual explicit formula (compare [#283](https://github.com/porarrirr/yamamura-conjecture/pull/283) or Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 5.12). In detail, Mellin inversion and shifting to $\Re s=-1/2$ give the pole, the nontrivial zeros and the possible zero at 0. By integration by parts twice the transform at $\sigma+it$ is
$O_w(hx^{\sigma-1}(1+|t|h/x)^{-2})$ uniformly on $-1/2\le\sigma\le2$. On the critical line summing this with the unit-interval count $O(\log(2Q(2+|t|)))$ gives $O_w(\sqrt x\log(2Qx))$. The shifted integral is $O_w(x^{-1/2}\log(2Qx))$ by the functional equation and absolute convergence at $3/2$. The residue at 0 is $O_w(h/x)$. These bounds are uniform in the conductor.

Take $x=n/j,\ h=x/(j+1)$. Subtract the character sum from the zeta sum, discarding prime powers of exponent at least two at cost $O(\sqrt x\log^2 x)$ and primes dividing $2B$ at cost $O_w(\log(2B))$. By (2), $\log Q\ll 1+jd^2$ and $j\ll n^{1/5-\epsilon/2}$. Thus
$$
  \sqrt x(\log^2 x+jd^2)=o(h),
$$
since $d\ll(\log n)^2$ and $j^{5/2}d^2=o(\sqrt n)$. A negative prime remains. Applying the same argument to $D$ on the first band $x=n,h=n/2$ shows $\log D>c\sqrt n$ for a sufficiently small absolute $c$, as asserted.

## 5. What cancellation would require

Now let $n=m^2$ be an odd square. Suppose the full product over nontrivial $b\mid n$ is square. For **each** nonempty subset of the small divisors above, the complement has exactly the same squarefree part. Thus any cancellation must meet the stated lower bound on shared support. In particular the small columns remain independent over $\mathbb F_2$ after omitting every prime up to $(c/2)\log n$ unconditionally, or $(c/2)\sqrt n$ under the hypotheses of §4, by the prime number theorem for the primorial. This statement concerns the columns separately. A prime odd in one column need not remain odd in the product.

For the set of **all** small divisors, the large divisors alone have to supply the same kernel. We have no upper bound excluding this, and the small set can be empty, for instance for large prime roots. This is the first unsolved step toward `odd-composite-witness`.

## Verification and controls

* [AdjacentHarmonic](../../Yamamura/Research/AdjacentHarmonic.lean) proves `cyclotomic_separation` and `cyclotomic_product_nonsquare` given a primitive root modulo $p$ for the two adjacent choices. No primitive divisor existence theorem is assumed as an axiom.
* [ConductorBandSeparation](../../Yamamura/Research/ConductorBandSeparation.lean) proves (3) in its unscaled form `packet_mod`, `triangular_separation`, and the full-product endpoint `symmetric_of_digit`. [ConductorAdjacentTransfer](../../Yamamura/Research/ConductorAdjacentTransfer.lean) connects the cleared auxiliary signs to those tests. The primitive divisor theorem, $j=2$ shortcut, analytic supply of test primes, size bounds and consequent uniform independence are paper arguments.
* Run `python3 Yamamura/Research/check_small_conductor_separation.py` (Python 3.12.16, standard library). At $m=1\,306\,305,\ n=1\,706\,432\,753\,025$ in strict Q3 the script uses $d=3,5,7,9,11,13,15$, **all** odd indices in that range, which all divide $n$. The digits $2,23,86,38,1366,5462,662$ give seven triangular rows and exclude all 127 nonempty square products, using the adjacent route for every $d>3$. The script checks the depth formula and reciprocal signs directly with modular arithmetic. A separate $7^{14}$ Band 2 test detects the full product, so this example is outside the residual set. The example tests the construction, without asserting it is past the asymptotic threshold.

# Density one for all conductor classes over a fixed core and a moving prime power

Paper proof candidate, [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) (also [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) when the root is prime). No assumption of GRH. The graph obligations for prescribed residual roots remain open.

## Statement

Fix an odd integer $A\ge1$, an integer $a\ge1$ and an integer $E>4a$. Write $C=A^2$, $H=2a$, $T=2^{k/2}$, $P=T^{2/E}$. Take primes $q\nmid A$ satisfying
$$
  \tfrac32 T^2 < n=Cq^H < \tfrac74 T^2.
$$
For each $d\mid n$, $d>1$, use the actual integer
$$
 R_d(n)=\operatorname{Res}(\Phi_d,L_n F_n),\qquad
 L_n=\operatorname{lcm}(1,\dots,n),\quad F_n=1+\sum_{i=1}^n X^i/i.
$$

**Claim.** As $k\to\infty$, the proportion of these $q$ for which all $(H+1)\tau(C)-1$ integers have independent classes in $\mathbb Q^\times/\mathbb Q^{\times2}$ tends to one. In particular this covers all $2a$ layers of $q^{2a}$ for every fixed $a$, in each sufficiently large strict third quarter up to a vanishing exceptional fraction.

More precisely, there is a constant $c=c(A,a,E)>0$. Except for a vanishing fraction of $q$, **every** subproduct involving at least one conductor divisible by $q$, with any additional factors of conductors dividing $C$, has negative Legendre symbol at no fewer than
$$
                 c\,\frac{P}{\log P}
$$
distinct primes $p$ in
$$
 I_P=\big((7/12)^{1/E} P,\ (3/4)^{1/E} P\big),\qquad p\equiv3\pmod8.
$$
These are simultaneous Band 2 tests, since $2p^E<n<3p^E$ throughout the block. The full product is among them. Its sign is $\chi_p((1+2^n)/3)=\chi_p(3(1+2^n))$ by telescoping the Band 2 factors. A negative sign is excluded by the residual definition, so the theorem bounds the relative size of that possible obstruction in this family. A testing prime is a unit place. The odd valuation of the product is guaranteed somewhere else. Independence does not count how many odd valuations survive in the full product.

The positive-lower-density constructions [#739](https://github.com/porarrirr/yamamura-conjecture/pull/739) and [#740](https://github.com/porarrirr/yamamura-conjecture/pull/740) vary a base with a fixed exponent and allow a fixed forbidden bank. Here the conclusion is density one for all layers including the fixed conductors, without that bank restriction. The squarefree-root approach in [#917](https://github.com/porarrirr/yamamura-conjecture/pull/917) uses shifts of nonproportional exponent vectors and a sign involution. With one variable and exponents $1,\dots,2a$ all vectors are proportional. We separate them by placing a permutation of order $j$ on a private CRT coordinate for each $j>1$. Subtracting the mean in each small-prime residue class handles shared factors between the periods. A second moment over the prime variable then gives positive-proportion coverage at the fixed power scale $P$ above.

## 1. Local signs and the fixed conductors

Write $H_J=\sum_{j=1}^J X^j/j$. At $p$ with $Jp^e\le n<(J+1)p^e$, $1\le J<p$, $e\ge1$, the cleared polynomial reduces to $(L_n/p^e)H_J(X)^{p^e}$. By the monic first argument of the resultant the reduction is valid even when the degree drops. Since $\varphi(d)$ is even for all our $d$ and $p$ is odd,
$$
 \chi_p(R_d(n))=\chi_p(\operatorname{Res}(\Phi_d,H_J))
$$
with $\chi_p$ the Legendre symbol including zero. For $J=2$ this is $\chi_p(\Phi_d(-2))$, since $H_2=X(X+2)/2$. The full product has the same rational square class as $\operatorname{disc}(F_n)$ by [the actual product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).

Here is the fixed-set case of the argument also developed quantitatively on the concurrent branch research/small-conductor-separation. Take any nonempty subset $S$ of the nontrivial divisors of $C$, and $d=\max S$. We need one fixed $J$ for which
$$
             \prod_{b\in S}\operatorname{Res}(\Phi_b,H_J)
$$
is a nonzero nonsquare in $\mathbb Q$. When $d=3$, take $J=2$, giving $3/4$. For $d>3$ take a primitive prime divisor $r$ of $2^{2d}-1$ by [Zsigmondy's theorem](https://doi.org/10.1017/prm.2020.6) (Theorem 2.2 in the linked paper). Thus $\operatorname{ord}_r(-2)=d$ and $r\ge2d+1$. For $J=2r,2r+1$, $rH_J$ reduces to $H_2^r$ at $r$. Only $\Phi_d$ has a common root, the single residue $-2$, and $\Phi_d$ splits into distinct linear factors over $\mathbb Z_r$. At the lift $x$ of that root, the two values of $rH_J(x)$ differ by $rx^{2r+1}/(2r+1)$, of valuation one. Both are divisible by $r$, so at least one has depth exactly one. The other evaluations are units, and removing the scale $r$ in the resultants changes valuations by even integers. This proves the assertion.

For this fixed rational nonsquare, the prime number theorem in fixed progressions supplies a negative character at some prime in $(n/(J+1),n/J]$ for every large $n$, by quadratic reciprocity. The reduction above applies with $e=1$. There are finitely many $S$, so the fixed columns are independent for every sufficiently large $n$ under consideration, with no density loss.

## 2. An elementary prime majorant

We use the following square weight twice. For $R\ge2$ take $\mathcal D$ to be the squarefree integers up to $R$, optionally excluding those divisible by one specified prime $r$. Set
$$
 G=\sum_{d\in\mathcal D}\frac1{\varphi(d)},\qquad
 \lambda_d=\frac dG\sum_{\substack{s\in\mathcal D\\d\mid s}}
             \frac{\mu(s/d)\mu(s)}{\varphi(s)}\quad(d\in\mathcal D),\qquad
 W(v)=\left(\sum_{\substack{d\mid v\\d\in\mathcal D}}\lambda_d\right)^2.
$$
We have $G\gg\log R$. Indeed, grouping the harmonic sum up to $R$ by radical gives the bound by $G$ with no exclusion, since $\sum_{\operatorname{rad}(v)=d}1/v=1/\varphi(d)$ for squarefree $d$. The optional exclusion loses at most a factor $1+1/(r-1)$. Also $\lambda_1=1$, $|\lambda_d|\le d$, and $W(v)=1$ on primes $v>R$. Since $\mathcal D$ is divisor closed, inversion gives
$$
 \sum_{d,e\in\mathcal D}\frac{\lambda_d\lambda_e}{[d,e]}
 =\sum_{s\in\mathcal D}\varphi(s)
       \left(\sum_{s\mid d,\ d\in\mathcal D}\lambda_d/d\right)^2=1/G.
$$
Here $[d,e]$ denotes the lcm. Thus on an interval of length $X$ the total weight is $X/G+O(R^4)$ by counting multiples. In the optional version the total on a residue class modulo $r$ is $X/(rG)+O(R^4)$ by CRT. In particular, with $R=P^{1/10}$ the number of primes in $I_P$ congruent to 1 modulo any prime $r\le\sqrt P$ is $O(P/(r\log P))$.

## 3. A positive proportion of useful periods

Put
$$
 \kappa=\frac14\prod_{r\mid C,\ r\text{ prime}}
              \left(1-\frac1{r-1}\right),\qquad
 \rho=\frac{\kappa}{4}\big((3/4)^{1/E}-(7/12)^{1/E}\big).
$$
Fix an arbitrarily large cutoff $Y>C+2$. For all sufficiently large $P$ we will have a set $\mathcal P$ of at least $\rho P/\log P$ primes in $I_P$. The constant $\rho$ is **independent of $Y$**. The threshold for $P$ can depend on $Y$.

Require $p\equiv3\bmod8$ and $(p-1,C)=1$, of relative density $\kappa$ among all primes. Write $M=(p-1)/2$ and $B_p=\prod_{r\le Y,\ r\text{ prime}}r^{v_r(M)}$. We impose three further requirements.

1. For each $j=2,\ldots,H$ we can choose distinct odd primes $\ell_j>Y$ from fixed finite lists with $\ell_j\equiv1\bmod j$, $\ell_j\parallel(p-1)$ and $\ell_j\mid\operatorname{ord}_p(-2)$.
2. $B_p\le U$ for some fixed $U=U(Y,C)$.
3. $2^{\omega(p-1)}\le(\log p)^4$ and $\operatorname{ord}_p(-2)>\sqrt p\,(\log p)^N$ for the fixed $N$ in §4.

**First requirement.** Use disjoint finite lists of primes $\ell>Y$ congruent to 1 modulo the respective $j$. Say that an $\ell$ succeeds if $p\equiv1\bmod\ell$ but $p\not\equiv1\bmod\ell^2$ and $-2$ is not an $\ell$-th power modulo $p$. Then $\ell$ divides the order, since the multiplicative group is cyclic. For any fixed lists the success events are independent in prime density, also independent of the initial congruences, with individual probabilities
$$
                \frac1\ell(1-1/\ell).
$$

Indeed, take the cyclotomic field of modulus $8\operatorname{rad}(C)\prod_\ell\ell^2$ over all listed primes. At 2 the ramification index is 4 because the odd cyclotomic part is unramified there. Adjoining a root of $X^\ell+2$ has degree $\ell$ over this field, as the valuation $4/\ell$ forces ramification index divisible by $\ell$. All $\ell$-th roots of unity are already present, so these extensions are cyclic and their distinct prime degrees give a product Galois group over the cyclotomic field. For a uniform cyclotomic automorphism the congruences are independent by CRT. Exactly $\ell-1$ of the $\ell(\ell-1)$ classes modulo $\ell^2$ satisfy the first two success conditions. At those coordinates a uniform lift acts on the $\ell$ roots by a uniform translation, independently across the coordinates, since it fixes the $\ell$-th roots of unity. The nonzero translations have no fixed root. Thus the densities follow by the [Chebotarev density theorem, Theorem 3.1](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3) applied to the conjugacy-invariant conditions in this splitting field. This is **natural** density and transfers to $I_P$ by subtraction since its relative width is fixed.

By the prime number theorem in each fixed progression $1\bmod j$ and partial summation, the sum of these success probabilities diverges for each $j$. Choose the lists successively, excluding previously used primes, so the probability of no success in each list is less than $1/(4H)$. This retains density at least $3\kappa/4$.

**Second and third requirements.** For each odd prime $r\le Y$, excluding $r^F\mid M$ costs density $1/\varphi(r^F)$. As $M$ is odd, a sufficiently large fixed $F$ loses at most $\kappa/4$ in total and gives a fixed bound $U$. The two size bounds remove only $o(P/\log P)$ primes. For the first use $\sum_{m\le P}2^{\omega(m)}\le\sum_{m\le P}\tau(m)\ll P\log P$. For the order bound use [Erdős–Murty, as stated in Elsholtz, Lemma 4.1](https://doi.org/10.1017/S000497271600023X) for the group generated by 2 with $\epsilon(t)=(N+2)\log\log t/\log t$, and $\operatorname{ord}_p(-2)\ge\operatorname{ord}_p(2)/2$. This proves the asserted lower bound for $|\mathcal P|$ with room to spare.

**Pairs.** For $p,p'\in\mathcal P$, call the pair bad if $M,M'$ share a prime $r>Y$. This includes the diagonal by requirement 1. The number of ordered bad pairs is
$$
       O\left((P/\log P)^2/Y+P^{3/2}\right)
$$
with an absolute constant. For $Y<r\le\sqrt P$ square the bound in §2 and sum. For $r>\sqrt P$ counting integers alone costs $O(\sum_{\sqrt P<r<P}(P/r+1)^2)=O(P^{3/2})$.

## 4. Separating all powers in a single row

Fix $p\in\mathcal P$, select one successful prime $\ell_j$ per list, and put $L=\prod_{j=2}^H\ell_j$. Decompose
$$
            -2=\theta \xi y\quad\text{in }\mathbb F_p^\times,
            \qquad \operatorname{ord}(\theta)=D_0\mid B_p,\quad
            \operatorname{ord}(\xi)=L,\quad \operatorname{ord}(y)=D.
$$
Here $D$ is coprime to $B_pL$. Indeed $p\equiv3\bmod8$ makes $-2$ a square of odd order dividing $M$, and each prime of $L$ divides the order exactly once. Take $\theta$ to be the entire component at primes up to $Y$.

Let $q$ initially range uniformly over **units modulo $M$**, conditional on *any fixed unit* $v=q\bmod B_p$. Write $u=q\bmod L$, $t=q\bmod D$. These latter two coordinates remain independent uniform units by CRT. All expressions $1-(-2)^{bq^j}$ for $b\mid C$, $0\le j\le H$ are nonzero because the $L$-component has order $L>1$. By cyclotomic inversion, each $\chi_p(\Phi_d(-2))$ for $d>1$ is the product of the raw signs
$$
 f_{b,j}(u,t)=\chi_p\!\left(1-\theta^{bv^j}\xi^{bu^j} y^{bt^j}\right)
$$
over $bq^j\mid d$ with $\mu(d/(bq^j))\ne0$. Here the divisor labels are formal pairs $(b,j)$ for the residue model, and actual divisors for prime $q\nmid C$. For $d>1$ the change of sign from $x^d-1$ to $1-x^d$ cancels. The map on the moving columns $j>0$ is triangular with unit diagonal in divisibility order, after removing the constant factors $j=0$. Consequently **any** selected subproduct involving a moving column has sign
$$
         F(u,t)=\sigma \prod_{j=h}^H\prod_{b\in B_j}f_{b,j}(u,t),
$$
where $\sigma=\pm1$, the $B_j$ are subsets of the divisors of $C$, and $B_h\ne\emptyset$, $h\ge1$.

For each $j>h$ multiply $u$ by $v_j$ supported on the coordinate $\ell_j$, of order exactly $j$ there and 1 elsewhere. Put $v_\epsilon=\prod_{j>h}v_j^{\epsilon_j}$, $\epsilon_j\in\{0,1\}$. Take the product of $F(uv_\epsilon,t)$ over this cube. Each exponent $j>h$ disappears by pairing the corners differing only in $\epsilon_j$. The remainder, up to a constant sign, is
$$
    \prod_{b\in B_h}\prod_\epsilon
       \chi_p(1-c_{b,\epsilon}y^{bt^h}),
    \qquad c_{b,\epsilon}=\theta^{bv^h}\xi^{b(uv_\epsilon)^h}.
$$
Each coefficient has order $D_0 L$, since $(C,p-1)=1$, and for fixed $b$ they are distinct. Indeed $v_j^h$ is nontrivial on $\ell_j$ for every $j>h$, and $bu^h$ is a unit modulo $L$. This includes the one-corner case $h=H$.

### Mean of the remaining product

For fixed $u$ write the last product as $g(t^h)$ where
$g(z)=\prod_{b,\epsilon}\chi_p(1-c_{b,\epsilon}y^{bz})$. Let
$$
 B=16+4\lceil\log_2 H\rceil,\quad N=BH+2B,\quad
 R=(\log p)^B,\quad
 \mathcal A=\{1\le s\le R:(s,D)=1\}.
$$
By inclusion-exclusion $|\mathcal A|\ge R\varphi(D)/D-2^{\omega(D)}\gg R/(\log p)^4$. Every fiber of $t\mapsto t^h$ on $(\mathbb Z/D)^\times$ has size at most $h^{\omega(D)}$ by cyclicity at each odd prime power. Multiplication by each $s\in\mathcal A$ preserves the uniform distribution on units, so Cauchy–Schwarz gives
$$
 \left|\mathbb E_{t\in(\mathbb Z/D)^\times}g(t^h)\right|^2
 \le h^{\omega(D)}\frac D{\varphi(D)}
    \mathbb E_{z\bmod D}\left|\mathbb E_{s\in\mathcal A} g(s^h z)\right|^2.
$$

Equal multipliers cost at most $1/|\mathcal A|$. For distinct multipliers $s,s'$ substitute $y^z=X^{J_0}$ with $X$ uniform in $\mathbb F_p^\times$, $J_0=(p-1)/D$. The product for this pair is the quadratic character of
$$
 \prod_{r\in\{s,s'\}}\prod_{b,\epsilon}
               (1-c_{b,\epsilon}X^{J_0 b r^h}).
$$
Put $m=J_0\max B_h\,\max(s,s')^h$. The maximal exponent occurs only for that pair $(b,r)$, and its coefficients are distinct. For one such coefficient $c$, there is a primitive $D_0 Lm$-th root $\alpha$ satisfying $\alpha^m=c^{-1}$ in the algebraic closure. Indeed $p\nmid D_0 Lm$ for large $p$, and the reduction map on units modulo $D_0 Lm$ to units modulo $D_0 L$ is onto. No factor of smaller exponent can vanish there, since $\alpha^v$ of order $D_0L$ would require $m\mid v$. Nor can a distinct coefficient at the same exponent vanish there. Thus this root is simple and the polynomial is not a constant times a square.

The [Weil bound for multiplicative characters, Theorem 2.2](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf#page=3) bounds that pair average by $O_{A,a}(R^h\sqrt p/D)$, using degree $O_{A,a}(J_0R^h)$ and removing zero. Altogether the squared mean is
$$
 \ll_{A,a}(\log p)^{4+4\log_2 H}
       \left(\frac{(\log p)^4}{R}+\frac{R^H\sqrt p}{D}\right)=o(1),
$$
uniformly in $u,v$ for fixed $Y$, since $D>\sqrt p\,(\log p)^N/(D_0L)$ with $D_0\le U$ and $L$ chosen from a fixed finite set. The mean of the cube product is therefore $o(1)$.

A negative cube product occurs with probability $1/2+o(1)$ and implies at least one negative corner. All corners have the same marginal law even after fixing $v$. Hence the negative sign probability of the selected subproduct on uniform units modulo $M$ conditional on each $v$ is at least $2^{-(H-h+1)}-o(1)$, in particular at least $\delta=2^{-(H+1)}$ for sufficiently large $P$. This lower bound is independent of $Y$. Its threshold can depend on $Y$ and every fixed auxiliary prime.

## 5. Passing from residue averages to primes in the block

Fix one subproduct with a moving column. Write $Q=(T/A)^{1/a}$, so $q$ ranges through primes in the fixed-ratio interval
$$
        \mathcal I=\big((3/2)^{1/H}Q,(7/4)^{1/H}Q\big).
$$
For $p\in\mathcal P$ use $M_p=(p-1)/2$. On units modulo $M_p$, let $Z_p$ be the negative-sign indicator of §4. Subtract its conditional mean given the residue modulo $B_p$, which is at least $\delta$. Extend the resulting $f_p$ by zero off the units. Thus $|f_p|\le1$ and
$$
 \sum_{\substack{z\bmod M_p\\ z\equiv v\bmod B_p}} f_p(z)=0
 \qquad\text{for every }v\bmod B_p,
$$
also for nonunits $v$. Every prime $q$ in $\mathcal I$ exceeds all $M_p$ for large $Q$.

For any pair outside the bad set, the product $f_p(z)f_{p'}(z)$ has mean zero over its full period $[M_p,M_{p'}]$. Indeed, first fix $z$ modulo $[B_p,B_{p'}]$. The two remaining coordinates modulo $M_p/B_p$ and $M_{p'}/B_{p'}$ are independent uniform residues by CRT, and both conditional means are zero. This argument handles all common factors at primes $\le Y$.

Put $\eta=1-4a/E>0$. We have $M_pM_{p'}\ll_A Q^{1-\eta}$. Apply §2 with no exclusion and $R=Q^{\eta/8}$. On multiples of any $l=[d,e]$ the product $f_p(z)f_{p'}(z)$ either vanishes identically if $(l,M_pM_{p'})>1$, or for a good pair sums to zero over each full period in $z/l$ by the previous paragraph. Therefore for good pairs
$$
 \left|\sum_{z\in\mathcal I\cap\mathbb Z} W(z) f_p(z)f_{p'}(z)\right|
 \ll M_pM_{p'} R^4 \ll_A Q^{1-\eta/2}.
$$
For bad pairs use the bound $O_{A,a,E}(Q/\log Q)$ from §2. Since $W$ is nonnegative and equals one at our primes, expanding the square, invoking §3 and dividing by the prime count gives
$$
 \mathbb E_{q\in\mathcal I,\ q\text{ prime}}
  \left|\frac1{|\mathcal P|}\sum_{p\in\mathcal P} f_p(q)\right|^2
 \ll_{A,a,E} \frac1Y+\frac{(\log P)^2}{\sqrt P}
                        + Q^{-\eta/2}\log Q.
$$
In particular the leading constant is independent of $Y$. If a prime $q$ has fewer than
$\delta\rho P/(2\log P)$ negative tests in the whole interval and progression, the centered average is at most $-\delta/2$. By Chebyshev the upper limiting proportion of such $q$ is $O_{A,a,E}(1/Y)$ for every fixed $Y$. The event being bounded is independent of $Y$. Letting $Y$ tend to infinity proves the assertion with $c=\delta\rho/2$. Take a union over the finitely many subproducts and invoke §1 for the fixed columns.

## Exact controls and scope

Run from the repository root with Python 3.12.16, standard library only.

    python3 Yamamura/Research/check_power_layer_rank.py

* At $p=28211$, $L=5\cdot7\cdot13$, $D=31$, the script checks all 8,640 units of the period. With $b=1,3,9$ and $j=1,2,3,4$, the eight-corner product cancels $j=2,3,4$ in every row. The surviving product is negative on 4,216 units. This is a finite residue-model check of the cube identity, without a small-prime component. Here the chosen auxiliary primes 5 and 7 are smaller than $C=9$, but are coprime to it, which suffices for this identity.
* At $q=9\,230\,485\,463$, $n=9q^4$ in the block $k=135$, fourteen primes in $I_P$ for $E=9$ certify all $2^{14}-1=16\,383$ nonempty products of the actual columns via §1. Eight primes detect the full product. The example is outside the residual condition. The displayed rank test uses the band congruence and does not require the auxiliary splitting conditions of §3.

The asymptotic proof is on paper. The choice of $Y$ and its finite prime lists precedes the limit, and the argument gives no uniform negative row at a prescribed exceptional $q$. The next obligation is to control the exceptional primes or find an independent witness there. Neither the fixed-degree target nor the verification boundary is changed.

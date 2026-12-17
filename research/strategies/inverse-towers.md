# A stronger effective bound from inverse residues at composite orders

Paper supplement to [effective-towers.md](effective-towers.md) for
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
All logarithms are natural. Fix any odd $b>1$. Put $g=b^2$,
$n=c^2g^t$ and $D_n=\operatorname{disc} F_n$. Uniformly for arbitrary
positive odd $c$ and intervals $u<t\le u+H$ with $u\ge0$,
$$
 \#\{t:D_n\text{ is a square in }\mathbb Q\}
 \ll_b H\,\frac{(\log\log\log H)^2}{\log\log H}.                        \tag{1}
$$
The same bound holds for the number of `Residual` roots $cb^t$ if
$c$ is a prime power or 1. This improves the rate in the main note.
We reuse its local singular calculation and logarithmic separation
(§§3–5), replacing the selection of orders and the entire level argument.
In particular an order can now select **different witness primes at
different exponents**. All estimates are effective. No individual
residual root is ruled out by the count alone.

## 1. The Jacobi sign, including shared factors

Compare the [exponent Euclidean algorithm in #198](https://github.com/porarrirr/yamamura-conjecture/tree/123fe2faacd23d59fec845d13a9bc2f31c0e2d58),
[the fixed shifts of #212](https://github.com/porarrirr/yamamura-conjecture/tree/74f7eaa1f742cbd80e36f4eefc529420fa30e990)
and [squarefree inverse candidates in #586](https://github.com/porarrirr/yamamura-conjecture/tree/27b22b7badd487e8ecb61183c49465917548afe6).
We need an inverse-residue formula with the factors independent of
the exponent separated out.

For odd $h$ put $C_h=(1+2^h)/3$ and
$R_i^{(h)}=(1-(-2^h)^i)/(1+2^h)$. For coprime positive $i,k$, write
$S_k(i)=+1$ if $k=1$ or the least positive inverse of $i$ modulo $k$
is at most $k/2$, and $-1$ otherwise. Then
$$
 \left(\frac{R_i^{(h)}}{|R_k^{(h)}|}\right)=
 \begin{cases} S_k(i),&h=1,\\ 1,&h>1.\end{cases}                        \tag{2}
$$
Parentheses denote the Jacobi symbol, including value 1 for
denominator 1. First reduce $i$ modulo $k$ by the geometric series
identity. The case $k=1$ is immediate. For $1<i<k$, both signed
geometric sums are 3 modulo 4 if $h=1$ and 1 modulo 4 otherwise.
An even index gives a negative sum, and at most one index is even.
Quadratic reciprocity with the numerator signs therefore gives a
minus sign on swapping exactly when $h=1$. The procedure also proves
coprimality by reduction to index 1. For the inverse sign,
if $j$ is the least positive inverse of $k$ modulo $i$, the inverse
of $i$ modulo $k$ is $(1+k(i-j))/i$. It is at most $k/2$ precisely
when $j>i/2$, since $1<i<k$. Thus the same recursion holds including
$i=2$. This proves (2).

Take an odd squarefree $d>1$ prime to $3g$, with no two distinct
prime factors $q,q'$ satisfying $q\mid q'-1$. Every prime divisor
$p$ of $P_d=\Phi_d(-2)>1$ has $\operatorname{ord}_p(-2)=d$.
Indeed $P_d$ is odd and any such $p$ dividing $d$ would have
order $d/p$ by $\Phi_{p e}(X)\equiv\Phi_e(X)^{p-1}\pmod p$ for
$p\nmid e$. This contradicts the restriction on pairs, or forces
$p=3$ if $d=p$. Otherwise use separability of $X^d-1$.
The inequality $P_d>1$ follows from $|-2-\zeta|>1$ at these roots
of unity. Also $\log p\le\log P_d\le d\log 3$.

Suppose $d\nmid c$ and let $r$ be the largest prime divisor of $d$
not dividing $c$. Write $d=r u$. The sign
$$
 J_d(t)=\left(\frac{C_n}{P_d}\right)
       =\left(\frac{3(1+2^n)}{P_d}\right)
$$
is nonzero by the order property. As $d$ is squarefree, Möbius
inversion gives $P_d=\prod_{e\mid u}(C_{re}/C_e)^{\mu(u/e)}$.
Each ratio has only prime factors with order divisible by $r$:
a factor of $C_e$ in $C_{re}$ cancels by LTE unless the prime is
$r$, which cannot divide $C_e$ by the pair restriction. Thus each
ratio is coprime to $C_n$. The signs of the Möbius exponents are
irrelevant for Jacobi symbols. In the following product set
$h_e=\gcd(e,c)=\gcd(e,n)$:
$$
 J_d(t)=
 \prod_{e\mid u,\ h_e=1} S_{re}(n) S_e(n)
 \ \prod_{e\mid u,\ h_e>1}
         \left(\frac{r}{C_{h_e}}\right).                              \tag{3}
$$
For $h_e=1$ this follows from (2). Otherwise put $h=h_e$.
For $k=e/h$ and $re/h$ we have
$C_{hk}=C_h R_k^{(h)}$ and $C_n=C_h R_{n/h}^{(h)}$.
Both $k$ are odd and prime to $n/h$ by squarefreeness and the
choice of $r$. They are prime to $C_h$ by the pair restriction:
a prime $q\mid k$ dividing $C_h$ would have order dividing both
$h$ and $q-1$ and hence order 1, impossible for $q\ne3$.
Consequently $R_k^{(h)}\equiv k\pmod{C_h}$ is coprime to $C_h$.
By (2) and reciprocity, using $R_k^{(h)}\equiv1\pmod4$,
$(C_n/R_k^{(h)})=(k/C_h)$. Multiplying the two symbols gives (3).

## 2. Choosing many orders

Use the parameters
$$
 R=\lfloor(\log H)^{1/10^7}\rfloor,\qquad L=\log\log R,\qquad
 Y=\exp(10^5 L^2),\qquad G=\exp(10 L),\qquad \delta=1/1000 .
$$
All estimates are for sufficiently large $H$ in terms of $b$.
We construct a set $\mathcal D$ of the orders above with
$$
 d\le R,\qquad M=\sum_{d\in\mathcal D}1/d\gg \log R/L^2.              \tag{4}
$$
Require the following properties.

* All prime factors $q$ exceed $Y$ and satisfy
  $\operatorname{ord}_q(g)\ge q^{0.49}$. There are at most $10 L$
  prime factors in $d$, and $\gcd(q-1,q'-1)\le G$ for distinct
  factors of the same $d$.
* If $d\nmid c$, the product $w$ of all prime factors of $d$ not
  dividing $c$ **other than** the largest such factor $r$ satisfies
  $w\le r^\delta$.

Here is a proof of supply uniform in $c$. For $\eta=10^{-8}$,
select primes $Y<q\le R^\eta$ independently with probabilities
$1/(q+1)$. Their product $d$ has probability $1/(Z d)$, where
$Z=\prod_q(1+1/q)\asymp\log R/L^2$ by
[Mertens' estimates, Theorem 8.10](https://personal.science.psu.edu/rcv4/CENT.pdf#page=119).
Condition on the largest selected prime $r\nmid c$ if one exists.
The smaller selections remain independent. Put $\lambda=\delta/10$.
Requiring no selected prime in $(r^\lambda,r)$ costs a probability
factor at least $\lambda/2$ by Mertens' reciprocal sum, even if
$r^\lambda<Y$. The expected sum of logs of selected primes
$\le r^\lambda$ is at most $\lambda\log r+O(1)$ by the logarithmic
Mertens estimate. Thus the second property holds with conditional
probability at least $\lambda/4$. If there is no $r$ it is automatic.
The unconditional probability $d>R$ is at most $\eta+o(1)$ by
the same logarithmic estimate and Markov's inequality. The empty
selection has probability $1/Z=o(1)$.

All the following deletions cost $o(1)$. For the number of factors
$k$ one has $\mathbb E2^k=O(\log R)$, so $k>10L$ is negligible.
On $U<q\le2U$, primes of too small order divide
$\prod_{i\le(2U)^{0.49}}(g^i-1)$, yielding $O_b(U^{0.98})$ primes
by the logarithm of the product. The reciprocal sum for $q>Y$
is $O_b(Y^{-0.02})$ by dyadic summation. For the forbidden divisibility
$q\mid q'-1$ sum $1/(qq')$ over $q>Y$ and $q'=1+jq\le R$,
obtaining $O((\log R)/Y)$. For a common divisor $h>G$ of two
shifted primes bound the sum by
$$
 \sum_{h>G}\left(\sum_{j\le R/h}\frac1{1+jh}\right)^2
 \ll (\log R)^2/G .
$$
This proves (4). For **two independent orders** sampled with weights
$1/(Md)$, the probability that they share a prime or have a cross
pair with $\gcd(q-1,q'-1)>G$ is
$O(1/Y+(\log R)^2/G)$ by the same estimates before conditioning
on the retained event, which has probability bounded below.
Call all other pairs separated.

## 3. The arithmetic signs on a common period

For a regular order ($d\nmid c$) we claim
$$
 |\mathbb E_* J_d|\ll_b (\log R)^{-3},\qquad
 |\mathbb E_* J_d J_{d'}|\ll_b (\log R)^{-3}                           \tag{5}
$$
for any separated regular pair. Here $\mathbb E_*$ denotes the
mean over a common period, using periods dividing $\varphi(d)$
and $\varphi(d')$. To treat the pair, fix $t$ modulo
$B=\operatorname{lcm}_{q\mid dd',\ q\ne r}(q-1)$, where $r$ is
chosen from $d$ as in §1. For the single-order assertion use $d'=1$
and omit its sign. Take the total period divisible by $B(r-1)$.
The sign of $d'$ is now fixed and all inverses in (3) except
those at $r$ are fixed. The inverse $n^{-1}\bmod r$ is uniform
on a coset of $\langle g^B\rangle$, of size at least
$$
 r^{0.49}/G^{20L}\ge r^{0.48}
$$
by the pair conditions and $r>Y$.

For any such coset, the distribution of its representatives divided
by $r$ differs from Lebesgue measure on each interval by
$O(r^{-0.04})$. Indeed, if the subgroup size is $T\le r^{2/3}$,
the [Heath-Brown–Konyagin energy bound](https://arxiv.org/pdf/1401.6611#page=10)
is $E\ll T^{5/2}$, where $E$ counts equal sums of two subgroup elements.
At nonzero frequency the additive character sum $S$ over the subgroup
has the same value on $T$ frequencies. The fourth moment by orthogonality
therefore gives $T |S|^4\le r E$ and $|S|/T\ll r^{-0.05}$.
If $T>r^{2/3}$ the second moment gives $|S|\le\sqrt r$.
The bounds apply to any multiplicative translate. The normalized
Fourier coefficients of an interval in $\mathbb Z/r$ have absolute
sum $O(\log r)$ by the geometric sum, proving the discrepancy claim.

Set $x$ equal to the representative of $(wn)^{-1}\bmod r$ divided
by $r$. For $e\mid w$, CRT gives
$$
 S_{re}(n)=f\big((w/e)x+\alpha_e\big),
$$
where $f$ is periodic with period 1, equal to $+1$ on the first half
and $-1$ on the second, and $\alpha_e$ is fixed. In fact the inverse
of $n$ modulo $re$, divided by $re$, equals modulo 1 the sum of the
inverse of $en$ modulo $r$ divided by $r$ and the inverse of $rn$
modulo $e$ divided by $e$ (zero for $e=1$). Boundary values do not
arise. In (3) the varying factors are exactly these $S_{re}$
for $e\mid w$. The product has $O(\sum_{e\mid w}w/e)=O(w)$ intervals
of constancy, as all prime factors exceed $Y$ and there are at most
$10L$. Its average over the coset thus differs from the integral by
$O(wr^{-0.04})$. In the integral the factor with $e=1$ has period
$1/w$ and mean zero. All other factors together have
$O(\sum_{e\mid w,e>1} w/e)$ jumps. The integral of the product is
therefore $O(\sum_{e\mid w,e>1}1/e)=O(L/Y)$, by integrating on
each period and charging only periods with a jump. For $w=1$ the
integral vanishes. This proves (5).

## 4. Prime selection and the count

If $d\mid c$, set $I_d=1$ and select a fixed prime divisor of $P_d$.
Otherwise let $I_d=(1-J_d)/2$. Whenever $I_d=1$, select the least
prime divisor $p$ of $P_d$ with $(3(1+2^n)/p)=-1$, which exists
by the definition of $J_d$. Write $I_{d,p}$ for the indicator
of selecting $p$, taking all indicators zero if $I_d=0$.
For each $d$, $\sum_p I_{d,p}=I_d$, and these indicators have period
dividing $\varphi(d)\le R$ by the order property. Each prime
belongs to only one order. There are $O(R^2)$ candidate primes
since $\log P_d\le d\log 3$.

Define $A=M^{-1}\sum_d I_d/d$. Then
$$
 \mathbb E_*\left(A-\frac12-\frac{1}{2M}\sum_{d\mid c,\ d\in\mathcal D}
                           \frac1d\right)^2\ll_b(\log R)^{-3} .        \tag{6}
$$
Indeed the centered expression is the sum of $-J_d/(2Md)$
over the regular orders. Expand its square and use (5) and
the bound on nonseparated pairs from §2. Replacing period averages
by averages $\mathbb E$ over our interval costs $O(R^2/H)$ after
expansion, since each term has period at most $R^2$.

Apply §§4–5 of [the main note](effective-towers.md) with
$Q=(2R)^{1000}$, $m\le R^2$. The proof uses $\log p\le R$ only
up to constant factors, and $\log H\ge R^{10^7}$ gives
$m\exp(Q^{500})/H=o(R^{-300})$. Thus the same precision applies
to $Z_p=1_{J_p}(u_p(t))/|J_p|$ in that note, including on every
class of a pair period. The bad digit estimate also applies with
$\log p\le R\log 3$ since $p\exp(-5R)$ is still negligible.
Put
$$
 E=\frac1M\sum_{d,p}\frac{I_{d,p}}d (Z_p-1).
$$
Then $\mathbb E E^2\ll_b 1/M$. For distinct nonadjacent primes in
the graph of §4 of the main note, the centered pair contributes
$O_b(R^{-12})$ before its weights by averaging on its pair period.
Even summing over $O(R^4)$ pairs is harmless. For the diagonal
and adjacent pairs, the conditional absolute mean of
$(Z_p-1)(Z_{p'}-1)$ is $O(\min(d,d'))$. The indicator product is
constant on the pair class. For each $d,p$ there are at most two
such $p'$ including itself. Bounding the product by $I_{d,p}$ gives
a total contribution at most
$$
 \frac{O(1)}{M^2}\sum_{d,p}\frac{\mathbb E I_{d,p}}d\le O(1/M).
$$
This use of the indicators is essential when a single order has
many prime factors available.

For singular orders use $B_p$ from §5 of the main note and put
$C=M^{-1}\sum_{d\mid c,\ d\in\mathcal D}B_{p_d}/(d|J_{p_d}|)$
with $p_d$ the fixed prime. Then $\mathbb E C\ll_b Y^{-1/3}$.
After deleting $t\le4R$, on the square-discriminant event one has
$A+E\le C$ by §3 of that note. This requires $A\le1/4$,
$|E|\ge1/8$ or $C\ge1/8$. By (6), the second moment of $E$ and
Markov's inequality the proportion is
$$
 \ll_b (\log R)^{-3}+1/M+Y^{-1/3}+R^2/H\ll_b L^2/\log R .
$$
This gives (1) since $\log R\sim10^{-7}\log\log H$.
For $c=1$ or a prime power, remove all single-prime orders before
starting. They have mass $O(L)=o(M)$ by Mertens' estimate, so
all bounds persist and every remaining test is regular. The same
argument now applies to `Residual`.

The estimate is a mathematical proof candidate. The [order cutoff obstruction](../failures/tower-order-cutoff.md)
shows why the selected tests alone cannot give pointwise coverage.
The first remaining goal is to rule out square discriminants at the
exponents those tests miss.

## 5. Reproduction

Run `python3 Yamamura/Research/check_inverse_towers.py` with CPython
3.12.16, standard library only. For (2) the script checks $h=1,3,5,7$
and all coprime positive $i,k\le128$ (40,172 evaluations). For (3)
it takes all odd squarefree $5\le d\le1000$ prime to 3 with no
distinct prime factors $q,q'$ such that $q\mid q'-1$, using every
odd $1\le n<2d$ not divisible by $d$. The formula depends only on
$n$ here, using $\gcd(n,e)$ for $h_e$. These 280 orders give
138,358 comparisons with direct Jacobi symbols, including 8,926
with $1<\gcd(n,d)<d$. This tests the algebraic identities on general
odd exponents. The subgroup estimates, choice of orders and analytic
bounds remain on paper.

## 6. Uniformity in the target squareclass

The bound (1) holds with the same implied constant for
$[D_n]=[a]$ for **any** $a\in\mathbb Q^\times$. This extends the
conclusion from the trivial class. It gives
$\gg_b \log\log H/(\log\log\log H)^2$ distinct discriminant classes
on the progression.

Keep all selected primes and indicators. At each candidate $p$ choose
one fixed phase interval, either $[0,\log_p2)$ or $[\log_p2,\log_p3)$,
as follows. In the first band $p^e F_n$ reduces to $X^{p^e}$,
so the resultant with the monic $G_n$ has residue 1 by its even degree
and constant term 1. Since $n$ is a square, $D_n$ has even valuation
and square unit part. For a regular order, in the second band the
residue of the resultant is
$2^{1-n}(1+2^n)/3$ by evaluating at $0,-2$ and applying Frobenius.
When the prime is selected this is a nonsquare unit. Hence use the
first band if the valuation of $a$ is odd or its $p$-adic unit part
is nonsquare, and the second band otherwise. For a singular order,
use the first band if $v_p(a)$ is odd and otherwise retain the second
band with its bad digit correction. In each case a selected phase
hit outside the bad digits rules out $[D_n]=[a]$.

Both intervals have length comparable to $1/\log p$ with absolute
constants. Their choice depends on the prime, its unique order and
the fixed $a$, independently of $t$. Thus the normalized variables
and their pair estimates in §4 apply verbatim, setting $B_p=0$ on
first-band tests. No restriction on the size of $a$ occurs.
The discriminants are nonzero, for example by separability as in
[`galois_iff_units`](../../Yamamura/Research/OddSquareReduction.lean).
The lower bound for the number of classes follows by division.

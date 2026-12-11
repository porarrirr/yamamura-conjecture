# Two prime bands for all degrees and rigidity of nearby discriminant classes

Mathematical research for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7637343639), exploration, node `target`. This is a paper proof candidate. The integer comparison lemmas in §5 have separate Lean proofs. The analytic inputs below are unconditional.

Write $D_n=\operatorname{disc}(1+\sum_{j=1}^n X^j/j)$ and $[x]$ for the class of a nonzero rational modulo squares. Write $\operatorname{sf}(n)$ for the positive squarefree part. In a block $B=[X,11X/10]$, restrict to $n\equiv1\pmod4$, $n>1$. Put $L=\log X$, $E=\exp(C\sqrt{L\log L})$ for a sufficiently large absolute constant $C$. All estimates below hold for sufficiently large $X$.

## 1. Conclusions

* For **any** class $A$, even one chosen after seeing the block, and any subinterval of length $H$ in $B$, the number of $n$ there with $[D_n]=A$ is
  $$
  \ll E\left(1+\sqrt{H/\sqrt X}\right).
  $$
  For $A=1$ and nonsquare $n$ this improves to $\ll E(1+\sqrt{H/X^{(1+\delta)/2}})$ for some absolute $0<\delta<1$.
* Consequently up to $Y$ there are at most $Y^{1/4}\exp(O(\sqrt{\log Y\log\log Y}))$ degrees $n>1$ with square discriminant, and the nonsquare degrees among them contribute at most $Y^{(1-\delta)/4}\exp(O(\sqrt{\log Y\log\log Y}))$. Here we use Proposition 1 of [Cullinan–Gajek-Leonard](https://math.colgate.edu/~integers/z39/z39.pdf) for the other residue classes and sum geometric blocks. Their introduction explains the Galois-group implication.
* Across **all** pairs $n,n+h\in B$ in the indicated residue class with $[D_n]=[D_{n+h}]$ and $0<h\le X^{\delta/4}$, there are only $O_\epsilon(L^{7+\epsilon})$ different ratios $n/h$. For any one fixed $h$ this bounds the number of starting degrees. When both discriminants are squares there are only $O_\epsilon(L^{6+\epsilon})$ ratios even for $0<h\le X^{\delta/2}$. The implied constants are independent of the gaps.

The first-band argument of #34 and #175 bounds the number of possible kernels. The second-band sieve of #228 treated the single kernel 1. The missing uniformity is that both the exponent and the **required sign** can vary with the kernel. We prove it below. We also keep the full mass of the zeros in #175 and obtain a separate rigidity result which uses no second-band sieve.

## 2. Two local tests

Let $G_n=F'_n=1+\cdots+X^{n-1}$. For $q=p^e$ with $e\ge1$, $p>3$, and $q\le n<3q$,
$$
D_n=nq^{-(n-1)}\operatorname{Res}(G_n,qF_n).
$$
Indeed the leading coefficient of $F_n$ is $1/n$, the discriminant sign is positive and $G_n$ is monic. Reducing the second argument modulo $p$ gives $X^q$ for $n<2q$ and $(X+X^2/2)^q$ otherwise. Multiplicativity, $G_n(0)=1$ and Frobenius give resultant residues
$$
1,\qquad 2^{-(n-1)}G_n(-2)=2^{-(n-1)}(1+2^n)/3
$$
respectively. This uses no separability. When $n=d t^2$, $p\nmid d$, the factor $t^2 q^{-(n-1)}$ is a rational square even if $p\mid t$. At a nonzero residue the valuation of $D_n$ is even and its unit character is respectively
$$
(d/p),\qquad (d/p)\,\chi_p(3(1+2^{d t^2})),
$$
with $\chi_p$ the Legendre symbol. For each $p$ prescribe the sign of the unit of a representative of $A$ after stripping all powers of $p$. This is well defined. A wrong sign excludes $A$ even if that representative has odd valuation. We allow every zero as a possible match.

## 3. A weighted count of possible first-band kernels

Let $\mathcal S_a$ consist of squarefree $1<r\le 2X^a$, $r\equiv1\pmod4$, for which $(r/p)=1$ at every prime $4X/5<p<9X/10$ not dividing $r$. For $a=1,2$,
$$
|\mathcal S_a|\ll_\epsilon L^{4a-1+\epsilon},\qquad r>X^\delta\quad(r\in\mathcal S_a).
$$

Here are details of the saving of one logarithm over counting a single zero per character. Take a smooth nonnegative weight $w$ supported in $(4/5,9/10)$ with integral 1 and Mellin transform $W$. For the primitive even character $\chi_r=(\cdot/r)$, reciprocity and the prime number theorem give
$$
X^{-1}\sum_j\Lambda(j)\chi_r(j)w(j/X)=1+o(1).
$$
The omitted primes dividing $r$ cost $O(\log r/X)$ and higher powers cost $O(X^{-1/2} L^2)$. The smoothed explicit formula gives the same expression as
$$
-\sum_\rho X^{\rho-1}W(\rho)+o(1).
$$
Shift the Mellin integral of $-L'/L$ from 2 to $-1/2$. The trivial zero at 0 costs $O(1/X)$, the new line costs $O_w(X^{-3/2}\log(2r))$ by the functional equation, and rapid decay permits horizontal segments avoiding zeros. Zeros are counted with multiplicities. Real zeros contribute nonpositively. On the critical strip $|W(\rho)|\ll_w(1+|\Im\rho|)^{-4}$. The usual zero count $N(T,\chi_r)\ll(T+1)\log(2r(T+2))$ and dyadic summation give total absolute weight $O_w(L)$ and weight $o(1)$ above height $L$.

Put $J=\lceil\log L+C_0\rceil$ for a large fixed $C_0$. The zeros with $(1-\Re\rho)L>J$ cost at most $O_w(Le^{-J})<1/4$ per character. Thus every survivor needs a positive absolute constant of weighted mass from the remaining nonreal zeros. In strip $j\le(1-\Re\rho)L<j+1$, each contributes at most $O_w(e^{-j})$. Over **all** primitive characters of conductor $\le 2X^a$ the number in that strip up to height $L$ is
$$
\ll_\eta ((2X^a)^2 L)^{(2+\eta)(j+1)/L}
\ll_\epsilon \exp((4a+\epsilon/2)(j+1))
$$
for $0\le j\le J$ and sufficiently small fixed $\eta>0$. This is Jutila's near-one estimate as stated in the proof of [Klurman–Mangerel–Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17), since the lower edge eventually exceeds $4/5$. Summing **with** $e^{-j}$ gives the asserted $L^{4a-1+\epsilon}$.

For the lower cutoff use the [quantitative Linnik theorem, Theorem 2](https://terrytao.wordpress.com/2015/02/22/254a-notes-7-linniks-theorem-on-primes-in-arithmetic-progressions/) as in #34. Multiply the formula for reduced classes modulo $r$ by $\chi_r$ and sum. The main term vanishes. Any exceptional term is zero or $-x^\beta/\beta$ by orthogonality, hence nonpositive on differencing the two endpoints. The absolute error at each endpoint is $O(x(\exp(-c\log x/\log r)+\log^2(r)/r))$. For $r\le X^\delta$ choose $\delta$ sufficiently small to satisfy the theorem's size condition and make the first error small, then handle bounded $r$ by the fixed-modulus prime number theorem. The resulting upper bound is less than $X/20$, contradicting $X/10+o(X)$ from the primes. Decrease $\delta$ below 1 if necessary.

Every prime in this interval is in the first band throughout $B$ and divides no degree there. Thus for $A=1$ the possible $d$ belong to $\{1\}\cup\mathcal S_1$. For arbitrary $A$ fix one occurring kernel $d_0$ if any. Each other $d$ gives $r=\operatorname{sf}(d d_0)\in\mathcal S_2$ by cancelling the common signs. Multiplying by $d_0$ again recovers $d$ modulo squares, hence uniquely. This costs at most $1+|\mathcal S_2|$ kernels independently of the height of $A$.

## 4. Uniform sieve on every remaining kernel

We include the details to check uniformity as $d$ moves. Fix one possible $d$. The allowed positive $t$ lie in an interval of length at most $T=H/(2\sqrt{dX})$ by differencing square roots. We show that at most $(1+\sqrt T)E$ match the prescribed signs, enlarging $C$ as needed. The proof adapts #228 §§2–5.

Put
$$
e=\lceil\sqrt{L/\log L}\rceil,\quad P=(X/2)^{1/e},\quad
I=((3/4)^{1/e}P,P].
$$
For every prime $p\in I$ and every degree in the block, $2p^e\le n<3p^e$ since $3p^e>9X/8$. Write $W=|I|\asymp P/e$, $M=W/\log P$. We have $\log P\asymp\sqrt{L\log L}$ and $e\ll\log P$.

**Supply of orders.** There are $\gg M$ such primes with a prime $Q>P^{0.55}$ dividing $\operatorname{ord}_p(2)$ and with $pQ$ coprime to $d$. Indeed the total weight $\sum_{p\in I}\log(p-1)$ is $(1+o(1))W$ by the prime number theorem with logarithmic savings. Split each logarithm over prime powers $\ell^j\mid p-1$, each contributing $\log\ell$.

* Powers up to $P^{0.49}$ contribute at most $(0.49+o(1))W$ by [Bombieri–Vinogradov](https://kskedlaya.org/ant/chap-bombieri.html) at both endpoints. Divide the progression Chebyshev weights by the minimum $\log p$ on $I$ and use $\sum_{\ell^j\le z}\log\ell/\varphi(\ell^j)=\log z+O(1)$. The moduli are distinct and the weighted errors are negligible since $e\ll\log P$.
* Higher powers $j\ge2$ above that threshold cost $O(P^{0.755}\log^2 P)$ by counting multiples up to $P$. For $\ell\le P^{0.245}$ sum the geometric tail starting above $P^{0.49}$, and for larger bases start at the square.
* For primes $P^{0.49}<\ell\le P^{0.55}$ the interval Brun–Titchmarsh bound $2W/((\ell-1)\log(W/\ell))$ and partial summation give at most $(2\log(0.51/0.45)+o(1))W$. Here $\log W/\log P\to1$.

These coefficients sum to less than $0.75$. The remaining large factor $Q$ is unique and simple. If it misses the order, $p$ divides some $2^j-1$ with $j\le P^{0.45}$, costing $O(P^{0.9})$ primes by the logarithm of the product. Discard $p\mid d$ and $Q\mid d$ **before** grouping. Since $d\le 11X/10$ there are $O(L)$ forbidden primes, and each forbidden $Q$ occurs in at most $P^{0.45}$ numbers $p=1+bQ$. This loss is $o(M)$ uniformly.

Group by $b=(p-1)/Q$. Since $\sum_{b\le P^{0.45}}1/b\ll\log P$, some common $b$ gives $m\gg Z/(e\log^2 P)$ distinct $Q\le Z=P/b$, each exceeding $P^{0.55}$. Freeze $t=c+2bj$ in each odd class modulo $2b$. In $\mathbb F_p^*$ write $2=g z$ with $g^b=1$ and $z$ of order $Q$ by coprimality and the order condition. Thus
$$
2^{dt^2}=u (z^d)^{x^2},\qquad u=g^{dc^2},\quad x=t\bmod Q.
$$
The map $j\mapsto x$ is bijective modulo $Q$. Since $Q\nmid d$, $z^d$ still generates the order-$Q$ subgroup.

**Either prescribed sign.** Set $f(y)=\chi_p(3(1+u(z^d)^y))$. For $R=32$ let $A(y)=R^{-1}\sum_{a=1}^R f(a^2 y)$. Multiplication of $x$ by $a$ permutes $\mathbb F_Q$, so the mean of $f(x^2)$ equals the mean of $A(x^2)$. Distinct $a,c'\in[1,R]$ give a correlation sum over $y$ of absolute value $\le (2R^2+1)\sqrt p+1$. Indeed average the characters of $\mathbb F_p^*$ trivial on the subgroup to obtain its indicator. In each twist the product
$$
(1+u Z^{a^2})(1+u Z^{(c')^2})
$$
has a simple nonzero root over the algebraic closure, since both factors are separable for large $p$ and have different degrees. In powers of a primitive character the exponent there is $(p-1)/2$, unaffected by the twist at 0. The multiplicative Weil bound in terms of distinct roots applies (Lidl–Niederreiter, *Finite Fields*, Theorem 5.41). The extra 1 allows removal of zero. Consequently
$$
|\mathbb E_x f(x^2)|^2\le 2\mathbb E_y A(y)^2
\le 2/R+2((2R^2+1)\sqrt p+1)/Q.
$$
The first inequality uses Cauchy–Schwarz and at most two preimages under squaring. At most two $x$ give zero. Thus **each** sign occurs on at least $Q/3$ inputs for large $P$, uniformly in $d,u$ and the prescribed class. The factor $(d/p)$ simply selects which sign to forbid.

**Counting.** For each class modulo $2b$ use an interval of $N=\lceil T/(2b)\rceil+1$ consecutive $j$. The [arithmetic large sieve](https://kskedlaya.org/ant/chap-largesieve2.html) with level $D=\lfloor\sqrt N\rfloor$ gives at most
$$
(N+D^2)\left/\left(2^{-k}\binom m k\right)\right.,\qquad
k=\lfloor\log D/\log Z\rfloor,
$$
since every product of $k$ selected primes is at most $D$ and each forbidden-to-allowed ratio is at least $1/2$. An empty allowed set already gives zero. For $k\ge1$, $k\ll L/\log P$ and $m\gg Z/(e\log^2 P)\gg k$. The log denominator is at least
$$
k\log Z-O(k\log L)\ge \tfrac12\log N-O(\sqrt{L\log L}).
$$
This remains true for $k=0$ since then $\sqrt N<Z+1$. Summing over classes costs at most $2b\le2P^{0.45}$ times the per-class bound. Absorb this and the polylogarithmic number of kernels from §3 into $E$. Using $d\ge1$, or $d>X^\delta$ for nonsquare degrees in the identity class, proves §1.

## 5. Rigidity at short separations

Suppose $n,n+h\in B$, $h>0$, have the same discriminant class. Their first-band characters agree. Write $n(n+h)=r u^2$ with $r$ squarefree. Then $r=1$ or $r\in\mathcal S_2$. The first case implies that both degrees have the same kernel $d$, so $h\ge d(2\sqrt{n/d}+1)>2\sqrt X$. Thus for $h\le X^{\delta/4}$ one has $r>X^\delta$.

For two such pairs with the same $r$, write $m(m+k)=r v^2$. Set $N=\lceil X\rceil$, $H_0=\max(h,k)$. Then $H_0^4\le r$, $n,m\ge N$ and both endpoints are below $2N$. The identity
$$
((2n+h)v)^2-((2m+k)u)^2=h^2v^2-k^2u^2
$$
forces the two squares to agree. Otherwise, if the left square is larger, their gap is at least $(2n+h)v$, whereas $h^2v^2\le\sqrt r\,v^2<2Nv$. Interchange the pairs for the reverse inequality. Hence $hv=ku$, $nv=mu$ and $nk=mh$. Each $r$ supplies at most one ratio, giving the first bound. This is `product_kernel_ratio` in [KernelBandSpacing.lean](../../Yamamura/Research/KernelBandSpacing.lean).

If both discriminants are squares, fix the ordered degree kernels $d,e\in\{1\}\cup\mathcal S_1$. They differ for $h\le X^{\delta/2}$ by the same spacing observation, so $de>X^\delta$. For two pairs with these ordered kernels the cross-products $m(n+h)$ and $n(m+k)$ are both $de$ times squares, each at least $N^2$. Distinct such values differ by at least $2N\sqrt{de}$, while $|mh-nk|<2N\max(h,k)\le2N\sqrt{de}$. This gives $nk=mh$ for each of the $O_\epsilon(L^{6+\epsilon})$ ordered choices. The Lean lemmas `scaled_square_gap`, `ratio_le` (apply twice) and `fixed_gap_unique` check the integer comparison and uniqueness at a fixed gap.

## 6. What is still open

For a prescribed $n=t^2$ all the first-band signs are positive. The second-band argument bounds the size of the intersection of the allowed residue sets but can still leave a singleton. The spacing results also allow an isolated exception. The first outstanding goal on the square branch is to force a nonsquare full discriminant for each such residual $t$ in the third dyadic quarter. A negative second-band sign suffices, but the estimates above do not force it. The nonsquare branch still needs exclusion of individual surviving $d> X^\delta$ and their parameters. No GRH or independence of prime signs was used.

Reproduce the integer proofs with `lake env lean Yamamura/Research/KernelBandSpacing.lean` and the repository audit with `python3 scripts/verify.py`. The explicit formula, density estimate, sieve and discriminant connections are paper arguments. No finite enumeration of degrees enters the proof.

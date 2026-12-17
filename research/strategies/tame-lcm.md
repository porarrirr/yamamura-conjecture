# Counting upper conductors together by the surviving local orders

Research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Finite Lean proof](../../Yamamura/Research/TameLcm.lean) ·
[Integer checks](../../Yamamura/Research/check_tame_lcm.py).

For odd $m\ge3$, set $n=m^2$, $L=\log m$, $\ell=\log L$. Write
$R_d=\operatorname{Res}(\Phi_d,A_n)$ for $1<d\mid n$, with
$A_n=\operatorname{lcm}(1,\ldots,n)(1+\sum_{i=1}^n X^i/i)$.
For $1\le B\le L$ put $D=\{d>1:d\mid n,\ n/d\le B\}$.

**Paper claim.** Uniformly for sufficiently large odd $m$,
$$
 \sum_{\substack{p\le n\ {\rm prime}\\
       \exists d\in D:\ v_p(R_d)\ {\rm odd}}}\log p
 \ll m B\,\ell^{10}/L.                                                   \tag{1}
$$
There is no zero assumption in (1). Under RH and GRH for primitive quadratic
characters, for $B\le L/\ell^{11}$ every nonsquare subset product from $D$
has odd valuations of total log weight $\gg m$ above $n$. In particular
deleting all primes up to $n$ preserves all relations on these squareclasses.

We use the compression, harmonic row bound, completion and sieve of
[#982 §§1,3–6](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md).
Its bound is $O(mB^{3/2}\log(2B)\ell^8/L)$, still preferable for small $B$.
The difference in (1) is the cost of summing over primes absent from a
conductor. We retain the actual loss of odd order in the length of each
sieved interval. The extra divisor count this introduces uses only small
primes. We obtain the necessary saving from the large primes separately.
This concerns unbounded $\omega(m)$, in contrast to the power savings for
bounded $\omega(m)$ in
[#998 §2a](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md).

## 1. Finite inequality

Let $S$ be a finite set of odd primes with $1\le a_r\le r/2$.
Let $G=\operatorname{lcm}_{r\in S}a_r$, and for $U\subseteq S$ write
$u=\prod_{r\in U}r$, $j_U=\operatorname{lcm}_{r\in S\setminus U}a_r$
(empty lcm one). Then
$$
 \sum_{U\subseteq S} \frac{2^{|U|}}{u}\frac G{j_U}
   \le \tau(G)\prod_{r\in S}(1+2/r).                                    \tag{2}
$$
For fixed $j=j_U$, every such $U$ contains $A=\{r:a_r\nmid j\}$.
Since $G\mid j\prod_{r\in A}a_r$, the summand is at most
$\prod_{r\in U\setminus A}(2/r)$. The map $U\mapsto U\setminus A$
is injective in this fibre. Sum the Euler product bound over $j\mid G$.
The Lean theorem **TameLcm.budget** proves (2) after multiplication by
$\prod_{r\in S}r$, even for arbitrary natural indices satisfying the two
bounds on $a_r$. Only this finite argument is formalized here.

## 2. Length of the interval for each omission

Primes dividing $n$ have weight at most $\log n$. For the others let
$R=\operatorname{rad}(m)$, $J=m/R$, $W=n/R=RJ^2$, and $y=p\bmod R$.
Take $a_r$ to be the odd part of the order of $y$ modulo $r$ for **every**
$r\mid R$. Write
$$
 g=\operatorname{lcm}_{r\mid R}a_r,\quad
 F=(\operatorname{ord}_n(p))_{\rm odd},\quad
 \gamma=(g,W),\quad t=g/\gamma,\quad h=(F,W),\quad Q=n/h.
$$
Then $\gamma\mid h$ and $F=ht$: the extra prime powers in local orders
after lifting have lcm dividing $W$. Since $W$ is odd, $h$ also equals
the gcd with the full order. Compression in #982 therefore still applies:
for given $y,h$ there is at most one class modulo $Q$, also componentwise.
Indeed for two lifts use the lcm of their full orders as exponent, whose
gcd with $W$ is $h$, and apply odd-prime lifting to their difference.

For a witnessing $d$, let $f=\operatorname{ord}_d(p)$ and take
$S=\{r\mid R:r\text{ prime},\,r\le\sqrt B\}$, $U=\{r\mid R:r\text{ prime},\,r\nmid d\}$.
Then $u^2\mid n/d$, so $U\subseteq S$. By #982, $f$ divides $v_p(R_d)$,
hence is odd. All components outside $U$ have odd order.
Write $g'=\operatorname{ord}_{\operatorname{rad}(d)}(p)$. We have
$$
 \frac Ff\ \bigg|\ \frac{n}{du}\frac G{j_U}.                             \tag{3}
$$
Indeed the prime powers retained in $d$ cost at most their respective
ratios of moduli in lifting (each ratio annihilates the reduction kernel).
For each missing $r$, $r^b\Vert n$, the extra odd local order divides
$r^{b-1}a_r$. The factor $j_U$ already divides $f$, so multiplication by
$G/j_U$ supplies all missing $a_r$. This proves divisibility, and
$G/j_U\le u$ also gives $F\le Bf$.

The nonzero-root part of the leading harmonic polynomial has degree
$k-1$ where $k=\lfloor n/p^e\rfloor$ and $p^e\le n<p^{e+1}$.
Consequently $pf<n$. The harmonic rows of #982 §6 give
$(f/g')^2<2k$: over the field of degree $g'$ group the terms by exponent
modulo $f/g'$. Rows with the same length cannot be as numerous as their
length by the Cauchy determinant. These two inequalities give
$$
 p<Q\,\frac{B G}{u j_U t},\qquad p F^2<2B^2g^2 n.                         \tag{4}
$$
The first length depends only on $h$, $U$ and the tame orders.
In particular $p<BQ$. We sum over $U$ even if a prime has more than one witness.

## 3. Discarding exceptional classes

Here and below bounds on numbers of candidates precede multiplication by
$2L$ for their log weights. For fixed $U$ put $k_0=\omega(m)$,
$e_U=\sum_{r\mid R,\,r\notin U}(v_2(r-1)-1)$ (prime indices only).
There are $\varphi(R)2^{-k_0+|U|-e_U}$ allowed $y$.
The crude count by compression is at most
$$
 2B\varphi(R)2^{-k_0+|U|-e_U}\tau(W)
 \le 2Bm\,2^{|U|-e_U}J^{-1/3}.
$$
Indeed $r^a\Vert m$ contributes $a\le r^{2(a-1)/3}$ to
$2^{-k_0}\tau(W)$. A saving $L^{-4}$ against $Bm2^{|U|}$ is sufficient
for any error, since $\sum_{u\le\sqrt B}2^{\omega(u)}\ll\sqrt B\log(2B)$.
This disposes of $J>L^{12}$ or $2^{e_U}>L^4$.

Set $Z=\exp(L/\ell^2)$. We detail the cutoffs from #982 §3 to track
the use of odd parts.

* For $h<Z$ with all $r\mid R$ at most $Z^4$, a uniform divisor of $W$
  has probability $\ll\exp(-c\ell^2)$ of being this small. Apply Markov
  to $h^{-1/\log Z}$, using independent inclusion probabilities at least
  $1/2$ and $(1+\exp(-v))/2\le\exp(-cv)$ on $[0,4]$.
* Otherwise for $h<Z$ fix $r>Z^4$. It occurs just once in $m$ and is
  outside $U$. If $t\le L^{10}$ its order divides $g<ZL^{10}$,
  so at most $O(Z^2L^{20})$ classes at $r$ are possible out of at least
  $(r-1)/(2L^4)$. For $t>L^{10}$, $p<Q/L^9$. With other components fixed
  the progression has step $Q/r^2$, and the component modulo $r^2$
  must be an $(r-1)$-st root of unity as $r\nmid h$.
  The [Heath-Brown–Konyagin bound](https://doi.org/10.1093/qjmath/51.2.221)
  by completion gives $O(r/L^9+r^{7/8}\log r)$ hits. Indeed the roots
  are the $x^r$ for $1\le x<r$, the nonzero frequencies divisible by $r$
  give sum $-1$, and the normalized interval coefficients have absolute
  sum $O(\log r)$. Both estimates save at least $L^4$.
* For $h\ge Z$ put $H=\prod_{r\parallel m,\,r\mid h}r$.
  Then $h/H\le J^3$, $\log H\ge L/(2\ell^2)$. Fix the components outside
  $H$. Candidates lie in a progression of step $Q/H$ coprime to $H$.
  The allowed subgroup $\mathcal A$ modulo $H$ has size $H^{1-o(1)}$
  by the bound on $e_U$. In $N$ consecutive positions any subgroup
  $\mathcal C$ has $N|\mathcal C|/H+O(H^{1/2+o(1)})$ hits: expand in
  characters and use the prime Gauss sums by CRT, bounding the complete
  sum at frequency $b$ by $\sqrt{H(b,H)}$ and summing by gcd.
  Thus $p<Q/L^4$ costs $O(|\mathcal A|/L^4)$ per progression.
  For the rest (4) forces $t\le L^5$ and
  $\gamma^2>h/(2B^2L^4)$, hence $\gamma>Z^{0.4}$.

**Separate the small prime factors.** Write $\gamma=\gamma_s\gamma_b$
with $\gamma_s$ supported on $S$ and $(\gamma_b,\prod_{r\in S}r)=1$.
Apart from an acceptable error, either
$$
 \tau(\gamma)\ge L^3\quad\text{or}\quad
                   \tau(\gamma_b)\ge L/\ell^6.                          \tag{5}
$$
Indeed if both fail then $\omega(\gamma)=O(\ell)$, so
$\log\operatorname{rad}(\gamma_s)=O(\ell^2)$.
There are $\exp(O(\ell^2))$ possible $\gamma,t$ by choosing primes from
the $O(L)$ primes of $m$, exponents of size $O(L)$ and $t\le L^5$.
For the primes $r_1<\cdots<r_s$ of $\gamma_b$,
$2^s<L/\ell^6$. Some $r_i$ must satisfy
$$
 r_i>\exp(\ell^3)\operatorname{rad}(\gamma_s)\prod_{j<i}r_j.
$$
Otherwise iterating gives $\log\operatorname{rad}(\gamma)
\le 2^s(\ell^3+O(\ell^2))=o(\log Z)$, impossible since
$\gamma\mid RJ^2$ and $\gamma>Z^{0.4}$.
This prime lies outside $U$. Among its allowed components, the proportion
of orders dividing $\gamma t$ is at most
$2L^4(r_i-1,\gamma t)/(r_i-1)\ll L^{33}\exp(-\ell^3)$,
since the gcd divides $J^2 t\operatorname{rad}(\gamma_s)\prod_{j<i}r_j$.
Sum over the possible pairs and use compression even allowing every $h$.

## 4. Sieve with the shorter lengths

Keep $U,h$ and the fixed components outside $H$. Partition the remaining
allowed components by $g,G,j_U$. There are $H^{o(1)}$ triples:
$g\mid ht$ with $t\le L^5$, $h\le H L^{36}$, and $j_U\mid G\mid g$.
Each part $\mathcal E$ is a linear combination of subgroup indicators
with absolute coefficient sum $H^{o(1)}$. Use Möbius inversion three
times on the lcm over all indices, over $S$, and over $S\setminus U$.
Each divisibility test on an odd part is a subgroup condition at free
indices and a constant test at fixed ones. Thus the completion bound
still applies to each part. Ignore any part not meeting (5) or
$\gamma\mid h$, $t\le L^5$.

Let $C=BG/(u j_U t)\le B$. In $0<p<CQ$, before primality is imposed,
the count divisible by $a$ prime to $n$ is
$$
 C|\mathcal E|/a+O(H^{1/2+o(1)}).
$$
Indeed the progression cut by $a$ has $CH/a+O(1)$ terms and step prime
to $H$. The upper bound sieve in #982 §4 with $z=H^{1/20}$ gives at most
$$
 \ll \frac{R}{\varphi(R)}\frac{\ell^2}{L} C|\mathcal E|
           + O(H^{7/10+o(1)})
$$
primes. For detail, sum the square of the divisor sum with weights
$\lambda_d=(d/M)\sum_{d\mid v,\,v\le z,\,(v,n)=1}\mu(v/d)\mu(v)/\varphi(v)$
on squarefree $d\le z$ coprime to $n$, with
$M=\sum_{v\le z,(v,n)=1}\mu^2(v)/\varphi(v)$. Then $\lambda_1=1$,
$|\lambda_d|\le d$, and the quadratic form with kernel $1/[d,e]$
equals $1/M$ by expanding $(d,e)=\sum_{v\mid d,e}\varphi(v)$ and
inverting. Grouping reciprocals by radical gives
$M\ge\sum_{v\le z,(v,n)=1}1/v\ge(\varphi(R)/R)\log z$.
The error costs at most $z^4$ times the discrepancy, with at most
$z$ extra small primes. Even summed over the triples this is
$O(|\mathcal A|/L^4)$ per progression, sufficient by the crude count.

## 5. Summing over the missing sets

Reorder the main terms. At fixed $U,y$ there are at most
$\tau(W/\gamma)$ choices of $h$. The local inequality of #982 §2 gives
$$
 2^{-k_0}\tau(W/\gamma)\le \frac m{R\tau(\gamma)}.
$$
Indeed for $r^a\Vert m$, $i=v_r(\gamma)$,
$(2a-i)(i+1)\le a(a+1)\le2r^{a-1}$.

For **all** $U$ use the same uniform random odd-order components modulo
$R$. At a missing prime the allowed group has an additional independent
2-primary component, with no effect on $a_r$. Thus summing any
nonnegative function of the $a_r$ over allowed $y$ costs at most
$\varphi(R)2^{-k_0+|U|}$ times its expectation under this common law.
We may enlarge the collection of $U$ when bounding the main term.
After weighting primes by $2L$, it suffices to bound, pointwise in
the odd components satisfying (5),
$$
 mB\ell^2\sum_{U:\ u\le\sqrt B}
       \frac{2^{|U|}}{u}\frac G{j_U}\frac1{t\tau(\gamma)}.               \tag{6}
$$
When $\tau(\gamma)\ge L^3$ use $G/j_U\le u$ and the crude sum
$O(\sqrt B\log(2B))$. Otherwise $G$ has prime factors only in the
range $\le\sqrt B$ and divides $g=\gamma t$. Since $\gamma\mid W$,
$G\mid\gamma_s t$, hence $\tau(G)\le\tau(\gamma_s)t$.
By (2), the sum in (6) is at most
$$
 \frac{1}{\tau(\gamma_b)}\prod_{r\in S}(1+2/r)
          \ll \frac{\ell^6}{L}\log^2(2B)
          \ll \frac{\ell^8}{L}.
$$
The Euler product bound follows from Mertens' product estimate, or
directly by retaining $u\le\sqrt B$ in the fibre proof and using
$\sum_{v\le\sqrt B}\tau(v)/v\le(1+\log\sqrt B)^2$ for the unforced part.
This proves (1).

## 6. Consequence and open obligation

Assume RH and GRH for primitive quadratic characters in this paragraph.
A nonsquare product $V$ of the positive $R_d$ has squarefree part $b>1$.
For primes in $(3n/4,9n/10)$ the reduction of $A_n$ is a nonzero
monomial, giving a square unit at every conductor by even degree and
constant term one of $\Phi_d$. Hence the primitive character of
$\mathbb Q(\sqrt b)$ takes value one there. The smooth explicit formula
of #982 §5 with a fixed nonnegative nonzero weight supported inside
this interval after scaling by $n$ gives $n\ll\sqrt n\log(8b)$:
prime powers of exponent at least two cost $o(n)$ and the conductor
is at most $4b$. Thus $\log b\gg m$. When $B\le L/\ell^{11}$,
(1) removes only $O(m/\ell)$, proving the stated consequence.
If the full product is square then the complement of each such $V$
must match every one of these retained parities.

There is a further consequence of the same RH and GRH hypotheses using
[#998 §1](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md).
For any fixed $0<c<\sqrt{\log 2}$ one may also require
$p\,\operatorname{ord}_d(p)>n\exp(c\sqrt L)$ simultaneously at every
$d\in D$. Indeed choose $c<c'<\sqrt{\log 2}$. Failure at any index
implies $p\,\operatorname{ord}_n(p)\le n B\exp(c\sqrt L)\le n\exp(c'\sqrt L)$.
Above $n$ the cited counting argument for $B\le L$ bounds the total weight
of these primes with an odd valuation in $D$ by $o(m)$, independently of
which index failed. The bound (1) handles the other side of $n$.

At a prescribed residual root we still need to exhibit a nonsquare
product whose odd valuations do not all cancel with its complement.
In particular (1) supplies no nonsquareness when all upper products
are squares. Neither #871 nor the fixed theorem follows here.

## Reproduction

Lean 4.36.0, repository Mathlib pin and CPython 3.12.16.
The finite check enumerates all odd local orders dividing $r-1$ at
$r=3,5,7,11,13,17,19,23,31,43$ and every subset (786,432 summands).
It also checks (3) for $B=n/d$, all odd $3\le m\le65$, every unit
modulo $n$, and every $1<d\mid n$ at which that unit has odd order
(58,464 instances). These checks do not test the asymptotic estimates.

~~~sh
lake exe cache get
lake build Yamamura.Research.TameLcm
lake env leanchecker --verbose Yamamura.Research.TameLcm
python3 Yamamura/Research/check_tame_lcm.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/tame.json
~~~

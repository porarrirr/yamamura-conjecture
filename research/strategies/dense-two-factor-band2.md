# Dense pairs of orders from overlapping second-band windows

Supplement to [the adaptive sieve](adaptive-two-factor-band2.md) for
#870 and #871. This is a paper argument using exactly the same external
splitting estimate (K), the same prime interval and the same witness
threshold. With $P=(\log T)^{200}$ and $L=\log P$ it improves the bound
for the number of exceptional odd roots in $[T,21T/20]$ to

$$
\exp(O(L^2))=\exp(O((\log\log T)^2)).
$$

In particular the number of residual roots $m\le X$, prime and composite
combined, is $\exp(O((\log\log X)^2))$. Summing over geometric intervals
costs only $O(\log X)$, and the finitely many small intervals are harmless.
Section 6 gives a uniform bound at the same scale for each actual
discriminant squareclass. There is no claim for any prescribed residual
root.

The adaptive sieve loses two logarithms in the density of its bipartite
graph. We recover them by allowing a multiplier $j$ in $p-1=h j r s$.
All multipliers divide a single integer of manageable size. The key issue
is whether the extra primes all use the same few pairs $(r,s)$.
We bound these repetitions by a second moment over the moving intervals
and an upper-bound sieve. No correlation estimate between two different
finite fields is needed.

## 1. Many marked primes

Retain $A=\log(T^2/2)$ and the intervals $I_e$ of the adaptive sieve.
Write $\mathcal I=\bigcup I_e$, of length $W\asymp P/L$. Set
$J=L^3$. Take $\mathcal J$ to consist of the integers $j\in[J,2J]$
with some prime divisor $b\in[L^{1.4},L^{1.6}]$. We have
$|\mathcal J|\gg J$ by summing $J/b+O(1)$ over such $b$ and using
Mertens' theorem, since at most two can divide one $j$. Both $b$ and
$j/b$ are at most $2L^{1.6}$, so every $j$ divides

$$
\Lambda=\operatorname{lcm}(1,\ldots,\lfloor 2L^{1.6}\rfloor)^2,
\qquad \log\Lambda=O(L^{1.6}\log L)=o(L^2).
$$

Mark $j\in\mathcal J$ and a prime $P^{0.020}<r\le P^{0.021}$
with $jr\mid p-1$ for $p\in\mathcal I$ prime. We claim that
$\gg P/L^2$ marked triples $(p,j,r)$ also have a prime $s>P^{0.54}$
such that $r,s$ are simple factors of $p-1$ and both divide
$\operatorname{ord}_p(2)$.

Here are the details of the changes to §2 of the adaptive sieve.

* Use $C=\sum_{j,r}1/\varphi(jr)\asymp1$. The lower bound follows
  from the size of $\mathcal J$, the upper bound from
  $\sum_{j\le 2J}j/\varphi(j)\ll J$ by expanding the Euler factors.
  The short-interval estimate gives $(1+o(1))CW/L$ triples.
* Split $\log(p-1)$ into $\log(jr)$ and the prime-power contributions
  to $\log((p-1)/(jr))$. After dividing by $CW$ the first part costs
  at most $0.021+o(1)$. For $u$ prime and $u^a\le P^{0.437}$ use
  the modulus $jru^a\le P^{0.46}$ for large $P$ and
  $\varphi(jru^a)\ge\varphi(jr)\varphi(u^a)$, also when $u\mid j$.
  The multiplicity of each modulus is $O(J)$, absorbed by taking a
  larger fixed log saving in the same short-interval theorem.
  This contribution is at most $0.437+o(1)$.
* For $P^{0.437}<u\le P^{0.54}$ the extra factor $j$ changes the
  Brun–Titchmarsh denominator by $O(\log L)$, so the normalized bound
  remains $2\log(0.537/0.434)+o(1)$. The discarded higher powers,
  repeated $r$, and missing order factors each cost at most $O(J)$
  times the previous power-saving errors. In particular this uses (K)
  in exactly the same range.

The sum of the three main upper bounds is less than $0.90$, proving
the claim. For each retained triple set $n=(p-1)/j=hrs$.

## 2. Simultaneous window length

For **distinct** $j,k\in\mathcal J$ the real set

$$
\{n:1+jn\in\mathcal I,\ 1+kn\in\mathcal I\}                 \tag{1}
$$

has length $O(P/(JL^2))$ and $O(A/L^2)$ interval components.
The component count follows by combining the endpoints of the two
families. For the length, put $t=\log(1+jn)$ and $c=\log(k/j)$.
Here $L\le t\le L+\log 2$ and $1/(2J)\le |c|\le\log 2$.
Since $\log(1+kn)=t+c+O(1/P)$, both window conditions imply

$$
\|A/t\|\ll 1/L,\qquad
\|D(t)\|\ll 1/L,\qquad
D(t)=A/(t+c)-A/t,
$$

where $\|\cdot\|$ denotes distance to the nearest integer.
Indeed membership of $\exp(t)$ in $I_e$ gives
$0\le A/t-e<\log(5/4)/t$, and the error $O(A/(PL^2))$
is negligible.

The derivative $D'(t)$ has constant sign and magnitude
$\asymp A|c|/L^3\gg A/L^6\to\infty$.
Its near-integer set therefore has total length $O(1/L)$ and
$O(1+A/L^3)$ components. On each such interval of length $v$,
the near-integer condition for $A/t$ leaves length at most
$O(v/L+L/A)$, since $|(A/t)'|\asymp A/L^2$.
Summing gives $O(1/L^2)$ in the $t$ coordinate.
Now $dn/dt=e^t/j\ll P/J$, proving (1)'s length estimate.

## 3. Pair count

Let $F(d)=\prod_{\ell\mid d}(1+2/\ell)$ where $\ell$ ranges over
primes. For $j\ne k$ the number of integers in (1) with $1+jn,1+kn$
both prime is

$$
\ll \frac{P}{JL^4}\, F(jk|j-k|).                            \tag{2}
$$

To see this, cover the components by intervals of length
$N=\lfloor P^{0.95}\rfloor$ with total length
$O(P/(JL^2)+NA/L^2)=O(P/(JL^2))$.
In each interval restrict to the integers being counted in (1).
For any prime $\ell\le N^{1/16}$ not dividing $2jk(j-k)$ these integers
avoid two distinct classes modulo $\ell$ since both primes exceed $P$.
The [arithmetic large sieve](https://kskedlaya.org/ant/chap-largesieve2.html)
at level $\sqrt N$ bounds their count by $O(N/G)$, with

$$
G\ge\sum_{d\le\sqrt N}\prod_{\ell\mid d}\frac{2}{\ell},
$$

where the sum uses only squarefree products of the indicated primes.
The unrestricted product sum is $\gg (\log N)^2/F(jk|j-k|)$ by
Mertens' theorem. Under the corresponding probability weights the
expected $\log d$ is at most
$\sum_{\ell\le N^{1/16}}2\log\ell/\ell=(\log N)/8+O(1)$.
Thus at least half the weight lies below $\sqrt N$ for large $N$.
This proves (2).

We have $\sum_{1\le d\le 2J}F(d)^3\ll J$: expand with local
increments $(1+2/\ell)^3-1=O(1/\ell)$ and use convergence of
$\prod_\ell(1+O(1/\ell^2))$. Therefore

$$
\sum_{j\ne k\in\mathcal J} F(jk|j-k|)\ll J^2
$$

by submultiplicativity and Hölder applied to $F(j),F(k),F(|j-k|)$.

## 4. Extracting a dense graph

For $1\le n\le 2P/J$ let $w(n)$ count the $j\in\mathcal J$ for
which $p=1+jn$ occurs in at least one retained triple with that $j$.
There are at most $O(1)$ choices of $r$ for each $p$, so
$\sum_n w(n)\gg P/L^2$. By (2) and the preceding average,

$$
\sum_n w(n)^2 \le \sum_n w(n)+O(PJ/L^4)\ll PJ/L^4 .
$$

For the diagonal use $\sum_n w(n)\ll P/L^2$ from §1 and $J=L^3$.
Cauchy–Schwarz leaves $\gg P/J$ distinct integers $n$.
For each choose just one of its retained representations $n=hrs$
and one multiplier $j$. Bin $r,s$ into dyadic intervals starting at
$R,S$, respectively. There are $O(L^2)$ bins, hence one has
$\gg P/(JL^2)$ integers. Since $h\le2P/(JRS)$, one fixed $h$
gives at least $\gg RS/L^2$ distinct edges $(r,s)$, a positive
fraction of all possible prime pairs in those bins.

Each edge has its selected multiplier $j$, giving $p=1+h j r s$.
Distinct edges have distinct primes: the unique factor above $P^{0.54}$
determines $s$, then $jr$ determines $r$ because $j\le 2J<P^{0.020}$.
Freeze $m\bmod h\Lambda$ at cost $\exp(o(L^2))$, which fixes
$m\bmod hj$ for every edge. The CRT on an individual edge now
uses $hj,r,s$, which are pairwise coprime. The row correlation
calculation in §3 of the adaptive sieve applies without change.

## 5. Cost of the adaptive restrictions

In §§4–5 of the adaptive sieve replace $E\gg RS/L^4$ by
$E\gg RS/L^2$. The row and column counts remain $O(R/L)$ and $O(S/L)$.
Thus each record cuts $\gg S/L$ non-small columns, each column can be cut
$O(L)$ times, and there are $O(L)$ records. With at most $(2P)^2$
choices per record and the initial freeze this costs $\exp(O(L^2))$.
The two terminal alternatives retain $\gg Z/L$ prime restrictions
for $Z=R$ or $S$. In the column case discarding at most $\sqrt P$
violations per integer is harmless since $S\gg P^{0.54}$.
The larger sieve gives the same $O(P)$ exceptional integers per
description. This proves the stated bound.

The argument improves the count of possible survivors. It neither
produces a witness for every residual root nor bounds the possible
size of the largest survivor. The first remaining pointwise step is
still to exhibit an obstruction to a square discriminant at each
prescribed residual root.

## 6. Uniform squareclasses and large odd valuations

For every fixed choice of signs $\sigma_p\in\{-1,1\}$, the same bound
holds for odd roots giving fewer than $\lfloor\sqrt P\rfloor$ tests with
$\sigma_p\chi_p(3(2^{m^2}+1))=-1$. Multiply every entry on the edge for
$p$ by $\sigma_p$. This preserves row correlations, the one-zero bound,
and distinctness of the violated primes. All estimates are uniform in
the signs.

Let $D_n=\operatorname{disc}(F_n)$ and prescribe any rational squareclass
with squarefree integer representative $d\ne0$. For $n=m^2$, $m\ge3$ odd,
put $L_n=\operatorname{lcm}(1,\ldots,n)$ and
$R_n=\operatorname{Res}(F_n',L_nF_n)$. By the
[local resultant calculation](odd-square-galois-bridge.md),
$D_n=nL_n^{-(n-1)}R_n$ and on every band-two edge
$\chi_p(R_n)=\chi_p(3(2^n+1))$, including zeros. If $D_n$ is in the
prescribed class, $R_n=d z^2$ for a rational $z$.
Write $z=a/b$ in lowest terms, with $b>0$. Integrality of $R_n$
forces $b^2\mid d$, hence $b=1$. If $p\mid d$ take $\sigma_p=1$.
Then $p\mid R_n$, so the raw and twisted signs are both zero.
If $p\nmid d$, take $\sigma_p=\chi_p(d)$, making the twisted sign
$\chi_p(a)^2\in\{0,1\}$. These choices are independent of the root and
of the representation $z$. No reduction of a rational number modulo $p$
is needed, even when $p\mid m$.

The [Lean theorem BandTwoSquareclass.residue](../../Yamamura/Research/BandTwoSquareclass.lean)
proves directly that for odd $m$, squarefree $d$ and a band-two prime
$p\ge5$, if $d D_{m^2}$ is a rational square, then
$3(2^{m^2}+1)=d x^2$ for some $x\in\mathbb F_p$.
This includes $p\mid d$ and $p\mid m$.

Consequently, under (K),

$$
\sup_{d\in\mathbb Q^\times}
\#\{3\le m\le X:\ m\text{ odd},\ D_{m^2}\in d(\mathbb Q^\times)^2\}
\le \exp(O((\log\log X)^2)).
$$

For instance, fix $0<c<1/\log 2$ and put $y=c\log X\log\log X$.
There are at most $2^{1+\pi(y)}$ rational squareclasses supported on
primes up to $y$, including the choice of sign. By the prime number
theorem, at most $X^{c\log 2+o(1)}$ odd $3\le m\le X$ can have **no**
prime $\ell>y$ with odd $v_\ell(D_{m^2})$. These are valuations of the
actual discriminant. The proof gives no assertion that $\ell$ is one
of the test primes. For any nonempty set of $M$ odd roots in $[3,X]$, the dimension over $\mathbb F_2$ spanned by their
discriminant squareclasses is at least
$\log_2 M-O((\log\log X)^2)$, by counting distinct classes in the span.

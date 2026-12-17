# Which primes can cancel across the cofactor cut?

[Issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[Notation and band hypotheses](mixed-divisors.md) ·
[Lean](../../Yamamura/Research/MixedDivisors.lean) ·
[exact controls](../../Yamamura/Research/check_mixed_cut.py)

Write $m=bq$ with $q$ an odd prime and $3\le b<q$ odd. Put $n=m^2$,
$t=b^2$, $D=\{d>1:d\mid n\}$ and $S=\{d>1:d\mid t\}$.
Use $R_d=\operatorname{Res}(\Phi_d,L_nF_n)$ for this one degree,
$U=\prod_{d\in S}R_d$ and $V=\prod_{d\in D\setminus S}R_d$.
Thus $V$ includes **both** the $q$ and the $q^2$ layers. A shared prime
here means a prime with **odd** valuation in both $U$ and $V$.
The weight of a set of primes is the sum of their logarithms, counted once.

## 1. Results

Let $u$ be the odd part of $q-1$. Unconditionally, the shared primes
$\ell\le n$ have total weight
$$
 \ll b^2(qu)^{2/3}.                                           \tag{1}
$$
The stronger assertion in §3 counts even the primes dividing $U$
to arbitrary positive order, with a prescribed set of classes modulo $q$.
The estimate is useful for the intersection. The first power of $q$ in
the conductor would be too small for the single-side upper-layer bound of
[#966, §2](https://github.com/porarrirr/yamamura-conjecture/blob/2f315afb73873f83237e7e792b9e85cd86d7923a/research/strategies/large-conductor-support.md).

Assume the two band tests of [§3 of the companion note](mixed-divisors.md)
at $B=\lfloor c m\rfloor$ for fixed $c>0$. Its §4 gives a sufficient
smoothed estimate under quadratic Dirichlet GRH. Then, if the rational
discriminant is square, the following necessary conditions hold.

* Along any sequence with $q\to\infty$ and $b^3u^2=o(q)$,
  the shared primes **above $n$** have weight at least
  $(c\log 3-o(1))m$. This rules out cancellation using only primes through
  the degree, even if all their multiplicities are unrestricted. We do
  not assume or prove infinitude for any special shape of $q-1$.
* Without any restriction on $q-1$, fix $0<\epsilon<1/3$ and take
  $3\le b\le q^{1/3-\epsilon}$. The same lower bound holds for the
  union of shared primes above $n$ and shared primes $m<\ell\le n$
  satisfying all of the following conditions, with
  $f=\operatorname{ord}_q(\ell)$ and $j=\lfloor n/\ell\rfloor$:
  $$
   f\mid u,\qquad f>\frac{q^{1/2-\epsilon}}{b^{3/2}},\qquad
   f+2\le j<bq^\epsilon f.                                   \tag{2}
  $$
  These retained primes through $n$ must have odd valuation in at least
  one $R_{q e}$ with $e\mid b^2$. They divide **no** $R_{q^2 e}$.
  Their short polynomial $\sum_{i=1}^j X^i/i$ has zeros of orders
  dividing $b^2$ (nontrivial) and $qe$ (exact) in the same characteristic.

All claims are pointwise. The conclusions concern a prescribed degree
under the displayed assumptions, including if it is residual.
One very large prime could account for the whole weight.

## 2. Lower bound without a primitive-prime theorem

For any odd $t>2$ dividing $m^2$, take all its nontrivial divisors.
The integer product of their atoms is exactly $(2^t+1)/3$.
It is nonsquare since $3z^2=2^t+1$ is impossible modulo 4.
Whenever $2^t+1\le3\cdot3^B$, the second test proves nonsquareness
of the product of the actual resultants at the **unchanged** degree $m^2$.
The first test forces every representative $a$ with $U=az^2$ to satisfy
$|a|>3^B$. The full-product implication then forces a common squarefree
part of $|U|$ and $|V|$ exceeding $3^B$ if the discriminant is square.

This implication is **cofactor_overlap** in Lean and has no Granville
input. The intermediate **overlap_of_nonsquare** needs just the first
test and nonsquareness of the chosen product, with no height restriction
on the indices. In both ranges of §1, $t=b^2=o(m)$ so the displayed
height inequality holds eventually. Since neither product vanishes by
[the binary reduction](../../Yamamura/Research/ActualBinaryResultant.lean),
the shared weight is at least $B\log3$. The remaining arguments below
are paper proofs.

## 3. A bound from the two different sides

For $\ell\ne q$ with odd valuation in $V$, there is some $q\mid d\mid n$
with $v_\ell(R_d)$ odd. Then $f=\operatorname{ord}_q(\ell)$ is odd.
Indeed, multiplication by $L_nF_n$ on $\mathbb Z[X]/(\Phi_d)$ has
determinant $R_d$. Filter the $\ell$-primary part of its finite cokernel
by powers of $\ell$. The sum of the dimensions of the successive
quotients over $\mathbb F_\ell$ is $v_\ell(R_d)$. Each simple constituent
has dimension the degree of an irreducible factor of $\Phi_d\bmod\ell$.
If $x$ is any of its roots, $x^{d/q}$ is a primitive $q$-th root by
$\Phi_d(X)\mid\Phi_q(X^{d/q})$. Hence $f$ divides every such dimension,
even when $\ell\mid d$. In particular $\ell$ belongs to the subgroup of
order $u$ in $\mathbb F_q^\times$.

Now let $\mathcal C$ be **any** $h\ge1$ reduced classes modulo $q$.
We claim
$$
 \sum_{\substack{\ell\le n,\ \ell\mid U\\ \ell\bmod q\in\mathcal C}}
            \log\ell\ll b^2(qh)^{2/3}.                       \tag{3}
$$
Take $J=(qh)^{1/3}$, $Y=n/J$. Up to $Y$ ignore $U$ and apply the
[Brun–Titchmarsh inequality](https://math.dartmouth.edu/~carlp/aks240817.pdf#page=36)
in each class. Since $J\le q^{2/3}$, $Y/q\ge b^2q^{1/3}$ and the weight
is at most
$$
 \frac{2hY\log Y}{(q-1)\log(Y/q)}\ll b^2qh/J.
$$

Above $Y$ ignore the classes. Write $\ell^a\le n<\ell^{a+1}$,
$j=\lfloor n/\ell^a\rfloor$ and $H_j(X)=\sum_{i=1}^j X^i/i$.
Then $1\le j<J$ and $j<\ell$. The only terms surviving in $L_nF_n$
modulo $\ell$ are the multiples of $\ell^a$ in the index. This gives a
unit times $H_j(X)^{\ell^a}$. With $Q_t=1+X+\cdots+X^{t-1}$, monicity
and multiplicativity of the resultant show that every such prime
dividing $U$ divides the ordinary nonzero integer
$$
 C_{t,j}=\operatorname{Res}(Q_t,L_j H_j).
$$
In fact $H_j$ has no root of modulus one. For $j>1$, multiplying $H_j/X$
by $1-X$ gives 1 minus a sum of strictly positive multiples of $X^i$,
$1\le i\le j$, whose coefficients sum to 1. Equality in the triangle
inequality forces $X=1$, where $H_j$ is positive. For $j=1$ this is
immediate. Thus
$$
 \log |C_{t,j}|\le (t-1)\log\big(L_j(1+\log j)\big)\ll b^2 j
$$
by the elementary Chebyshev bound $\log L_j=O(j)$.
Summing over $j<J$ costs $O(b^2J^2)$, proving (3). Take $h=u$ and add
$\log q$ for the one omitted prime to obtain (1).
Dividing by $m$ gives $O((b^3u^2/q)^{1/3})$, proving the first conclusion.

## 4. What remains when the odd part is large

We discard sets of primes of weight $o(m)$, uniformly in the second
range of §1. The prime $q$ itself costs only $\log q$.

**Small orders.** Set $F=q^{1/2-\epsilon}/b^{3/2}$. The number of
classes of odd order at most $F$ is at most $F\tau(q-1)$. Applying (3)
to these classes costs at most $m q^{-2\epsilon/3+o(1)}$, using
$\tau(q-1)=q^{o(1)}$.

**Small products $\ell f$.** For $A=bq^\epsilon$ and fixed $f\mid u$,
the number of primes with $\ell f\le n/A$ and this order is at most
$$
 \min\!\left(\frac{b^2q}{A}+f,\frac{b^2 q^2}{Af}\right)
 \le \frac{b^2 q}{A}+\frac{bq}{\sqrt A}.
$$
Use the at most $f$ classes and then the trivial size bound.
Summing over orders and multiplying by $\log n$ costs $o(m)$.
If $\ell\le m$ and $\ell\mid V$, the polynomial above gives
$f\le j-1<n/\ell^2$ since the maximal exponent $a$ is at least 2.
Hence $\ell f<\sqrt{nf}\le m\sqrt q\le n/A$, so those primes are
discarded as well.

**The $q^2$ layer.** For completeness, use the two-prime count of
[#966, §3](https://github.com/porarrirr/yamamura-conjecture/blob/2f315afb73873f83237e7e792b9e85cd86d7923a/research/strategies/large-conductor-support.md).
If $\ell\le n$ divides any $R_d$ with $q^2\mid d$ and $\ell\ne q$,
then $g=\operatorname{ord}_{q^2}(\ell)$ divides $q(q-1)$ and
$g\le j-1<\min(\ell,n/\ell)$ by a nonzero root of $H_j/X$.
For each $g$ there are at most $g$ classes with $z^g=1\bmod q^2$.
Counting primes up to $n/g$ in these classes gives at most $b^2+g$.
Counting their unordered pair products including repetitions up to
$(n/g)^2$ gives at most $b^4q^2/g+g$ products. All products are distinct
by unique factorization. Splitting at $g=(b^2q)^{2/3}$ and using $g<m$
gives
$$
 O\!\left(\tau(q(q-1))\big(b^2+(b^2 q)^{2/3}+\sqrt m\big)\right)
$$
primes in total. Their log weight is $o(m)$ in our range.

For a surviving shared prime through $n$ we have $\ell>m$, so $a=1$,
$\ell\nmid n$, $j=\lfloor n/\ell\rfloor$, and $j<Af$. The common root
from $V$ has order exactly $qe$ for some $e\mid b^2$ and contributes at
least $f$ distinct Frobenius conjugates. At least one more nonzero root
from $U$ has order dividing $b^2$, different from each of these. Thus
$j-1\ge f+1$, finishing (2).

## 5. Exact controls and remaining question

Run with CPython 3.12.16 and SymPy 1.14.0.

~~~sh
python3 Yamamura/Research/check_mixed_cut.py
lake build Yamamura.Research.MixedDivisors
python3 scripts/verify.py --report .lake/mixed-audit-final.json
~~~

The code first compares $\gcd(Q_t,H_j/X)$ modulo every prime through
$n$ to divisibility of the direct integer resultant $U$ for
$(b,q)=(3,5),(3,7),(3,11),(5,7),(3,13)$. There are 754 checks with four
zero residues. It then enumerates the prime $q$ and all primes through
$n$ in the $u$ classes. The third column counts these candidates.
The fourth counts those still dividing $U$.

| $(b,q)$ | $n$ | candidates | left | negative sign for $U$ | negative sign for $UV$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $(3,449)$ | 1,814,409 | 2,101 | 0 | 604,819 | 604,811 |
| $(5,257)$ | 1,651,225 | 476 | 0 | 550,427 | 550,427 |
| $(7,257)$ | 3,236,401 | 904 | 0 | 1,078,813 | 1,078,807 |
| $(5,65537)$ | 107,377,459,225 | 67,124 | 0 | 35,792,486,413 | 35,792,486,419 |

All four degrees lie in the third dyadic quarter and all displayed
testing primes are in the second band. The two sign columns use
$3(2^t+1)$ and $3(2^n+1)$ respectively. These roots are outside the
residual set. This checks the sieve against exact integer data without
assuming either band test at growing height.

The next obstruction is to exclude the shared weight above $n$, together
with the narrow order range (2) when needed, at a prescribed residual
root. Neither the finite controls nor the size bounds exclude that
concentration. A prime root has $b=1$, so this particular cut is empty.

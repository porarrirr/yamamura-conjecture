# Periodic Cauchy compression of whole harmonic fibres

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7692674890).
Exploration, graph node `odd-composite-witness`. A paper argument for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
Compare [#712](https://github.com/porarrirr/yamamura-conjecture/pull/712)
and [#811](https://github.com/porarrirr/yamamura-conjecture/pull/811).
See also the [uniform lower-packet parity cut](periodic-cauchy-parity-cut.md).
The three algebraic steps in [PeriodicCauchy.lean](../../Yamamura/Research/PeriodicCauchy.lean) are indicated explicitly below.

Write $F_n(X)=1+\sum_{i=1}^n X^i/i$. Let $n=tu$, with $t,u$ odd,
$3\le t<u$. They need not be relatively prime.
At each prime $p>n$ work in an unramified splitting extension containing $\mu_n$,
normalize $v(p)=1$ and put
$$
 E_p(y)=\min_{x^t=y}v(F_n(x))\qquad(y\in\mu_u).
$$
There is an explicit nonzero integer $C$ below for which
$$
  \sum_{p>n} \log p\sum_{y\in\mu_u} E_p(y)
     \le\log C \ll (u^2/t)\log(2t).                         \tag{1}
$$
In particular the total depth, counted over individual roots, of any selection
of whole fibres on which all depths agree is $O(n^2\log(2t)/t^2)$.
This includes a fibre contained in a single Frobenius orbit. There is no
assertion about arbitrary pairs of contacts in unrelated fibres.

## 1. Generating a full row space

Put $K=\lfloor u/t\rfloor$, $h=2K$, $m=u-h$; then $m\ge u/3$.
Use the rational rows
$$
 M_{(a,k),j}=\frac1{a+t((j-k)\bmod u)}
 \quad (1\le a<t,\ 0\le k\le h,\ 0\le j<u).
$$
They are cyclic shifts. For $0\le k\le K$ the columns $K,\dots,u-1$
are Cauchy, with distinct nodes $r=a-tk$ and denominators $r+tj$.
There are $(K+1)(t-1)\ge u-K$ available rows, giving rank at least
$u-K$ by any square submatrix of that size (Lean: cauchy_nonsingular).

The polynomial $P(X)=\sum_{j=0}^{u-1}X^j/(1+tj)$ has no zero on the unit circle.
In fact its coefficients decrease strictly and are positive. In
$(1-X)P(X)$ the negative coefficients have absolute values summing to
the constant term, and equality in the triangle inequality at a zero forces
$X=1$ because the exponents 1 and 2 both occur. But $P(1)>0$.
Hence all cyclic shifts of its coefficient row span the full space, by
diagonalization on the $u$ distinct roots of unity. If adding the next value
of $k$ does not increase rank, the current span is shift-invariant, so it
is already full. The next $K$ values therefore suffice.

Order the rows by decreasing $r$: consecutive integers not divisible by $t$,
starting at $t-1$. The first $m$ form the base. On the last $m$ columns
$j=h,\ldots,u-1$ they give a nonsingular Cauchy block, since $k\le h$.
Choose $h$ further rows to complete a basis, writing $T$ for this square matrix.

## 2. Depth divisibility

For $x^t=y$, inverse Fourier projection onto exponents $a\bmod t$ gives
$$
 \frac1t\sum_{\epsilon^t=1}\epsilon^{-a} F_n(\epsilon x)
   =x^a\sum_{j=0}^{u-1}\frac{y^j}{a+tj},\qquad 1\le a<t.
$$
Thus each entry in the $y$-column of $T(y^j)_{j,y}$ has valuation at
least $E_p(y)$: a cyclic shift multiplies evaluation by $y^k$.
Distinct $u$-th roots have unit differences because $p>n$. The determinant
of the evaluation matrix is a unit, so
$v_p(\det T)\ge\sum_y E_p(y)$ (Lean: determinant_barrier).
The unused constant row and the constant term 1 are not changed in this argument.

## 3. Eliminating the long unwrapped part

For each extra row $r$, take the set $S$ of base nodes together with $r$.
Replace that extra row by
$$
 \sum_{i\in S}\lambda_i M_i,\qquad
 \lambda_i=\frac{\prod_{j=h}^{u-1}(i+tj)}{\prod_{\ell\in S,\ell\ne i}(i-\ell)} .
$$
On any unwrapped column $j\ge h$ this vanishes by Lagrange interpolation
of a polynomial of degree $m-1$ at $m+1$ nodes (Lean: cauchy_elimination).
Let $B$ be the resulting $h\times h$ block on columns $0,\dots,h-1$.
The factors $\lambda_r$ and the determinant of the base Cauchy block are
units at $p>n$. Indeed all nonzero row or column differences have size
less than $n$, and unwrapped denominators are between 1 and $n$;
the Cauchy block is also nonsingular over the residue field. Block expansion
gives $v_p(\det B)=v_p(\det T)$. The same implication, allowing zero minors,
holds for any chosen extra rows, so the gcd of any two nonzero reduced
determinant numerators is a simultaneous barrier.

## 4. Height

Let $b=ht$, $\Delta=(h+1)t-2<n$, and $L_s=\mathrm{lcm}(1,\dots,s)$. Put
$$
 D_0=L_\Delta^4\prod_{\ell\mid t,\ \ell\ \mathrm{prime}}\ell^{v_\ell(\Delta!)},
 \qquad D_1=L_b^2 {n\choose b}.
$$
Then $D_0$ clears every $\lambda_i$. For $\ell\mid t$, split the
differences to the left and right: their product divides the product of
the two side-length factorials, itself dividing $\Delta!$.
For $\ell\nmid t$, let $H$ be the length in integers of the interval
spanned by the base. We have $H(1-1/t)\le m+1$. For $d=\ell^j\le\Delta$,
the count in that interval of integers equal to $i\bmod d$ and not
divisible by $t$ is at most $H(1-1/t)/d+2$, by subtracting the
progression modulo $dt$. Allowing the extra node and omitting $i$ gives
at most $\lfloor m/d\rfloor+4$. The numerator progression has at least
$\lfloor m/d\rfloor$ terms divisible by $d$. This proves the claim.

For $j<h$, wrapped and unwrapped denominators lie in
$[1,b]\cup[n-b+1,n]$. The latter interval has at least
$\lfloor b/\ell^j\rfloor$ multiples of each prime power $\ell^j$,
and a multiple for each $\ell^j>b$ dividing a specified term contributes
one additional valuation to the binomial. Thus $D_1$ clears both intervals.

For every node $i$, with $s$ smaller nodes in $S$, the denominator
in absolute value is at least $s!(m-s)!$, hence
$$
 |\lambda_i|\le 2^mn^m/m!\le (6et)^u .
$$
The standard Chebyshev bound $\log L_s=O(s)$,
$\sum_{\ell\mid t}\log\ell/(\ell-1)\le\log t$,
$u<b\le2u$, and ${n\choose b}\le(en/b)^b$
give $\log(D_0D_1)\ll u\log(2t)$.
Thus $C=|\det(D_0D_1 B)|$ is a positive integer and
$$
 C\le h!\,[D_0D_1 (m+1)(6et)^u]^h .
$$
Together with §2–3 this proves (1). In a numerical sieve the common
denominator need not be constructed: use the reduced rational numerators.

## 5. Leading bands and whole-fibre consequences

Here is the short-row part, included to state exactly how the above-degree
test combines with the older Cauchy argument of
[#167](https://github.com/porarrirr/yamamura-conjecture/pull/167).
For $p\le n,\ p\nmid t$ write $e=\lfloor\log_p n\rfloor$, $b=\lfloor n/p^e\rfloor$.
With $A=L_nF_n,\ L_n=\operatorname{lcm}(1,\dots,n)$, reduction of $A$ is
a nonzero multiple of $H_b(X)^{p^e}$, $H_b=\sum_{i=1}^b X^i/i$, $b<p$.

If the latter vanishes throughout a nonzero $t$-fibre, $b\ge t$.
Write $b=kt+s,\ 0\le s<t$. Index the residue rows by $a=1,\dots,t$,
including the multiples of $t$ as the last row. At $y=x^t$ each row
$\sum_{j=0}^{l-1}y^j/(a+tj)$ must vanish, with $l=k$ for $a>s$
and $l=k+1$ otherwise. Indeed, dividing $H_b(X)$ by $X^t-y$
gives all these residues, with a nonzero multiplier $y$ for the last.
For fixed $l$, the numerator in the variable $a$ has degree at most
$l-1$ and nonzero constant term $t^{l-1}(l-1)!$. The row labels are
distinct modulo $p$. Hence $t-s\le k-1$ and $s\le k$. Consequently
$$
  k\ge(t+1)/2,\qquad b\ge k(t-1)+t+1\ge(t+1)^2/2 .
$$
For $n=9t^2,\ t\ge5$ odd, $b<3t$ (separate $p\le3t$ and $p>3t$),
so no such fibre occurs. For $n=7^4,\ t=7$ only $p=53,59,61,67,71,73$
survive this bound. The common gcd of the seven row polynomials in $y$
is 1 over each of the six prime fields, as checked below.

## 6. Exact controls and consequences for rational prime support

The first and last $h$ extra rows give the following reduced determinant
numerators. Bits refer to the absolute value. The unstripped gcd is 1
in each row.

| $n$ | $t$ | $u$ | $h$ | bits, first | bits, last |
|---:|---:|---:|---:|---:|---:|
| $57^2$  | 19 | 171 | 18 | 18287 | 20908 |
| $231^2$ | 77 | 693 | 18 | 105137 | 123684 |
| $237^2$ | 79 | 711 | 18 | 108293 | 117969 |
| $327^2$ | 109 | 981 | 18 | 159769 | 173168 |
| $49^2$  | 7 | 343 | 98 | 147969 | 172624 |

Thus at every prime $p\nmid t$, above **or** below the degree, there is
no $y\in\mu_u$ for which $A$ vanishes throughout $X^t=y$.
At $p>n$ the reduction of the characteristic-zero roots used in (1) is
bijective onto the corresponding finite-field roots, so the gcd test
really does exclude mod-$p$ contacts.

Put $R_d=\operatorname{Res}(\Phi_d,A)$. At $p\nmid t$ remove all
powers of $p$ from $d$, writing $d'$ for the remaining order.
The reduction of every primitive root of order $d$ has order $d'$.
If $t\mid d'$ and
$\operatorname{ord}_{d'}(p)/\operatorname{ord}_{d'/t}(p)=t$,
the Frobenius orbit over the lower root contains the entire fibre:
the extension degree is $t$ and the defining polynomial has degree
$t$. A contact would therefore contradict the test. Concretely:

* For $n=9q^2,\ q=19,79,109$, every prime $p$ dividing
  $R_{q^2}R_{3q^2}R_{9q^2}$ satisfies $p^{q-1}=1\bmod q^2$.
  Otherwise the order modulo $q^2$ acquires a factor $q$ not
  present modulo $q$ or in any order modulo a divisor of 9.
  In particular a prime splitting at $q$ can contribute upstairs
  only if it splits at $q^2$. Such split primes must exceed $n$:
  below degree $p=kq^2+1$ has $k=2,4,6,8$. For 2 the number
  is composite by 3; for 6 or 8 the leading band is a monomial;
  for 4 its sole nonzero candidate $-2$ is a nonsquare since
  $p=5\bmod8$, hence cannot have odd order. This strengthens a
  **cross-gcd** test such as #712 at $237^2$ to an upper-support
  restriction without a particular lower factor.
* For $n=231^2$, $d=77^2\cdot3^i$, $0\le i\le2$, every prime
  dividing $R_d$ satisfies $p^6=1\bmod49$ **or**
  $p^{10}=1\bmod121$. Otherwise the two orders each gain their
  own factor, since 7 and 11 divide none of 6, 10 or the possible
  orders at the 3-part. Their lcm gains a factor 77.
* For $n=7^4$, a divisor $p$ of $R_{7^j}$ with $2\le j\le4$
  must satisfy $p^6=1\bmod 7^j$. Indeed if the congruence fails
  then lifting from $7^{j-1}$ to $7^j$ multiplies the order by
  7, by the usual odd-prime lifting formula.

For completeness the primes $p\mid t$ in these conclusions are
handled separately. Put $d_0=n/p^{v_p(n)}$. For the first and third
bullets the gcd of $H_b(X)$ with $X^{d_0}-1$ is 1. For $t=77$
the reduced order still contains the other squared prime factor, so it
suffices that the gcd with $(X^{d_0}-1)/(X-1)$ is 1. The latter
distinction matters: at $p=11$ the identity is a root of $H_3$.

## Reproduction and limitations

[Exact checker](../../Yamamura/Research/check_periodic_cauchy_fibres.py).
Python 3.12.16 with python-flint 0.9.0, Lean/Mathlib 4.36.0:

```sh
python3 Yamamura/Research/check_periodic_cauchy_fibres.py
lake env lean Yamamura/Research/PeriodicCauchy.lean
python3 scripts/verify.py
```

The checker also compares the compressed and uncompressed determinant
identities at five small test pairs. The general height estimate, the
harmonic specialization and the support corollaries are paper arguments,
not consequences checked by the three standalone Lean lemmas alone.
No listed example newly excludes a residual root. Removing all complete
fibres does not remove sparse pairs or show that a rational prime has odd
total depth after multiplying all conductor factors.

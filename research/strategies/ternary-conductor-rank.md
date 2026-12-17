# Small primes and independence for conductors at powers of three

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Lean](../../Yamamura/Research/TernarySupport.lean) ·
[Integer verification](../../Yamamura/Research/check_ternary_rank.py).

Put $n=3^K$, $K\ge1$, $F_n=1+\sum_{i=1}^n X^i/i$,
$A_n=\operatorname{lcm}(1,\ldots,n)F_n$, and, for $1<d\mid n$,
$$
 R_d=\operatorname{Res}(\Phi_d,A_n),\qquad
 V_s=\prod_{1<d\mid s}R_d\quad(s\mid n).
$$
All $R_d$ are positive integers by
[nonvanishing](../../Yamamura/Research/ActualBinaryResultant.lean) and
conjugate pairing. If $K$ is even, the
[conductor product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
identifies the rational square class of $V_n$ with that of the discriminant.
Independence below is over $\mathbf F_2$ in rational square classes. Independence
above the degree uses only valuation parities at primes $p>n$.

* For each integer $B\ge1$ there is a list of $O(B)$ integers, independent
  of $K$ in **length**, containing every $p\le n$ with odd valuation at
  any $R_d$ for $n/d\le B$. The list is empty for $B\le3$.
* For **every** $K\ge4$, a product of any subset of
  $R_n,R_{n/3},R_{n/9}$ is a square if and only if all its valuations
  above the degree are even. This allows a small prime at the third conductor.
* At $K=2432$ all 2,432 classes are independent. The ten classes
  $R_{n/3^j}$, $0\le j\le9$, are independent even above the degree.
  Every nonempty product of those ten has an odd valuation at some
  $p>n$ with $p\equiv1\bmod 2\cdot3^{1208}$.

The first two assertions are proof candidates. The last uses exact finite
calculations. The Lean verification covers the two stated field and parameter
bounds in §1. No zero hypothesis enters these results.

## 1. A finite list independent of the height

For $p\le n$, write $p^e\le n<p^{e+1}$ and $k=\lfloor n/p^e\rfloor$.
The terms with index divisible by $p^e$ give, up to a unit modulo $p$,
$$
 A_n(X)\equiv H_k(X)^{p^e},\qquad H_k(X)=\sum_{i=1}^k X^i/i .
$$
Here $k<p$. At $p=2,3$ we have $k=1$, so every $R_d$ is a unit, even in
the ramified case $p=3$.

Suppose $v_p(R_d)$ is odd. For $p\ne2,3$, all primes over $p$ in the
$d$-th cyclotomic field have residue degree $w=\operatorname{ord}_d(p)$.
The ideal norm formula makes $w$ a divisor of $v_p(R_d)$, so $w$ is odd
and $p\equiv1\bmod3$. This uses the same norm argument as
[#53](https://github.com/porarrirr/yamamura-conjecture/pull/53).
Set
$$
 f=\gcd(n,p-1)=3^{v_3(p-1)},\quad p=1+af,\quad u=n/f.
$$
In particular $a$ is positive and even, $3\nmid a$. Lifting the exponent
at 3 gives $w=d/\gcd(d,f)$. A common root $z$ of $\Phi_d$ and $H_k$
in the algebraic closure of $\mathbf F_p$ has order $d$. Its $w$ distinct
Frobenius conjugates have the same $w$-th power $y$, since $z^w$ has
order dividing $f$.

**Kernel-checked field bound** (`fibre_bound`). In any field in which
$1,\ldots,k$ are nonzero, let $w,k>0$. If $w$ distinct zeros of $H_k(X)/X$
have the same $w$-th power, then
$$
 w<k,\qquad w^2+w\le2k. \tag{1}
$$
The first inequality follows from the degree. Write $k=Aw+c$, $0\le c<w$.
Reducing modulo $X^w-y$ gives a polynomial of degree $<w$ vanishing at
all $w$ points. Thus each row
$$
 \sum_{j=0}^{l-1}\frac{y^j}{i+jw}=0,\qquad 1\le i\le w,
$$
where $l=A+1$ for $i\le c$ and $l=A$ otherwise. For a fixed length $l$
the numerator after clearing the denominators in a variable $i$ has
degree at most $l-1$ and value $\prod_{j=1}^{l-1}jw\ne0$ at zero
when the row group is nonempty. Hence $c\le A$ and $w-c\le A-1$.
This gives $w+1\le2A$, proving (1).

This formalizes the complete fibre implication including unequal row
lengths. For stronger paper bounds see
[#619](https://github.com/porarrirr/yamamura-conjecture/pull/619)
and the parallel [#987](https://github.com/porarrirr/yamamura-conjecture/pull/987).
The elementary bound keeps explicit constants for enumeration.

**Kernel-checked parameter bound** (`parameter_bound`). Add the hypotheses
$p=1+af$, $n=uf$, $kp\le n$, $u\le Bw$, in natural numbers. The last
inequality holds here because $n\le Bd\le Bfw$. Then
$$
 2a<u,\qquad a(u+B)<2B^2,\qquad a\ge2\ \Longrightarrow\ B>3. \tag{2}
$$
Indeed $ka<u$ and $k\ge2$, while
$a u(u+B)\le aB^2(w^2+w)<2uB^2$. For $a\ge2$ and $B\le3$ we
would have $w^2+w\le2k<3w$, forcing $w=1$ and then $2k<3$.

For $B>3$ enumerate $u=3^j\mid n$ with $u<B^2$, and the positive even $a$
prime to 3 satisfying (2). Retain $1+a n/u$. The sum of $u/2$ over
$u\le B$ and of $2B^2/u$ over larger $u$ is $O(B)$ by geometric summation.
For $B\le3$ return the empty list. The norm and Frobenius steps supplying
the hypotheses of the Lean bounds are paper arguments.

The parameter argument also applies to odd $n$ supported on $s$ primes
$\ell$ with $\ell-1$ a power of two, provided $d$ contains every such
prime and $p\nmid n$. Indeed odd order forces $p\equiv1\bmod\ell$
for each $\ell$, and the local orders are powers of distinct primes.
Hence again $w=d/\gcd(d,f)$ with $f=\gcd(n,p-1)$. Fixing all but one
exponent of $u\mid n$, the remaining choices form a geometric progression
and contribute $O(B)$. This gives $O_s(B(1+\log B)^{s-1})$ candidates
for these unramified primes. We make no corresponding claim here for
$p\mid n$ in this extension.

## 2. Why the first three classes lose no rank above the degree

Let $K\ge4$. For $d=n/9$, (2) gives only $u=9,27$, each with $a=2,4$.
Indeed $u>4$, $u<81$, and $a<\min(u/2,162/(u+9))$.
For $u=9,a=4$, $p=1+4\cdot3^{K-2}$, and $k=2$.
The only possible root is $-2$, a nonsquare since $p\equiv5\bmod8$.
It cannot have odd order.

For $u=27$ the fibre size is 3. When $a=4$, one has $k=6$ for every
$K\ge4$. Rows 2 and 3 would require $2y+5=y+2=0$, impossible.
When $a=2$, $K=4$ gives $p=7,k=1$, and $K=5$ gives $p=19,k=12$.
For $K\ge6$ one has $k=13$. At $k=12,13$ the last two rows, cleared
of denominators, are
$$
 40y^3+55y^2+88y+220,\qquad 3y^3+4y^2+6y+12.
$$
Their resultant is $-4771424$, prime to 19. For $k=13$ the first row
is $140y^4+182y^3+260y^2+455y+1820$. Its resultant with the second is
$23114514358180400$. The two absolute resultants have gcd 16. These
integer identities follow by the Sylvester determinants and exclude all
remaining $u=27$ cases.

Thus the only possible odd valuation below or at $n$ in the top three
is at $p=1+2\cdot3^{K-2}$, for $R_{n/9}$, with $k=4$. It requires a root
of $3X^3+4X^2+6X+12$ of order $3^{K-2}$ modulo $p$. We do not discard
this possibility.

To see why it does not lower the rank, put $M=2^{\lfloor\log_2 n\rfloor}$.
For each of these three $d$ we have $9\mid d$. Modulo 4 one has
$$
 A_n(X)\equiv cX^M+2X^{M/2}+2\delta X^{3M/2}
$$
with $c$ odd and $\delta=[3M/2\le n]$. Evaluate at all primitive $d$-th
roots and multiply. The leading product is 1 modulo 4 by even degree
and constant term 1. The linear correction vanishes since the sums of
the $\pm M/2$ powers of those roots are zero: the power maps permute
the primitive roots and $\mu(d)=0$. The congruence descends to the
integers. Every such subproduct is therefore 1 modulo 4. If all its
valuations at $p>n$ are even, its positive squarefree part is 1 or
$1+2\cdot3^{K-2}$. The latter is 3 modulo 4. This proves the equivalence,
including the converse which is immediate.

## 3. Two exact rank tests at a 3,855-bit degree

Set $K=2432$, $J=9$, $B=3^J$. Here $6\cdot2^{3852}\le n<7\cdot2^{3852}$.
We use two tests related to the sign matrices in
[#982](https://github.com/porarrirr/yamamura-conjecture/pull/982).
No prime distribution estimate is needed. The program sieves all primes
through $10^6$ in increasing order, using the largest $e$ with $\ell^e\le n$.
It checks band inequalities with integers. For each sign row it encodes
$-1$ as one and $+1$ as zero and discards the row if any entry is zero.
Gaussian elimination uses binary xor and the highest set bit for the pivot.

**First band.** The list from (2) has 10,220 entries before sieving.
All exceed 50,000, so removing integers divisible by primes through
50,000 cannot remove an eligible prime. We retain **1,569** distinct
integers, with no primality assumption on the survivors.

If $\ell^e\le n<2\ell^e$, $\ell\ge5$, then $A_n$ is a unit times
$X^{\ell^e}$ modulo $\ell$. Every $R_d$ is a nonzero square there, by
the constant term and the parity of $\varphi(d)$. Take as a row the
Legendre symbols of all retained integers at $\ell$. Full column rank
implies no nonempty subset has product with positive sign on every
retained row. If a product of the ten top classes has even valuations
at every $p>n$, its positive squarefree part is a product of a subset
of these integers, namely the actual odd-valuation primes. It is a square
unit on every retained row and hence is 1.

**Second band.** For $2\ell^e\le n<3\ell^e$, $\ell\ge5$, we have
$A_n$ equal to a unit times $(X(X+2))^{\ell^e}$ modulo $\ell$.
Multiplying over the nonidentity $s$-th roots for $s=3^i$ gives the
same Legendre symbol for $V_s$ as for
$$
 (2^s+1)/3,\qquad\text{or equivalently}\qquad 3(1+2^s).
$$
Each row uses all $i=1,\ldots,K$ by repeated cubing starting at 2.
The columns for the $V_{3^i}$ and those for the $R_{3^i}$ are related
by an invertible triangular change of basis. Full column rank rules out
every nonempty square subproduct. In particular the first test now
implies independence of the ten top classes above the degree.

| Band | Rank | Rows used | Zero-containing rows skipped | Last $\ell$ | Last $e$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 1,569 | 1,570 | 11 | 296,771 | 212 |
| Second | 2,432 | 2,436 | 0 | 953,873 | 194 |

**Location above the degree.** Apply the degree drop from
[#811](https://github.com/porarrirr/yamamura-conjecture/pull/811).
Here are the details for the lower conductors as well. Let $p>n$ with
$v_p(R_d)$ odd. As before $p\equiv1\bmod3$,
$w=d/\gcd(d,p-1)$, and the conjugates of a primitive root $z$ annihilating
$F_n$ have common $w$-th power $y$. This time $y\ne1$ has order dividing
$L=n/w$. For $w>1$ all the nonconstant rows $i=1,\ldots,w-1$ have
length $L$. Their Cauchy numerator has degree at most $L-2$ since
$\sum_{j<L}y^j=0$ and is nonzero at zero. Thus $w-1\le L-2$, giving
$w^2<n$, also true for $w=1$. At our degree this gives $w\le3^{1215}$
and for $d=n/3^j$,
$$
 p\equiv1\bmod 2\cdot3^{1217-j}\quad(0\le j\le9).
$$
Every prime with odd valuation in a product has odd valuation in some
factor. The claimed common congruence follows.

## 4. Reproduction and boundary

From the repository root with Lean and Mathlib 4.36.0 and CPython 3.12.16:

~~~sh
lake exe cache get
lake build Yamamura.Research.TernarySupport
python3 Yamamura/Research/check_ternary_rank.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/ternary-rank.json
~~~

The standalone Python program needs only the standard library and
assertions enabled. It first checks 18 exact norms at $1\le K\le6$,
$1\le i\le\min(4,K)$, $d=3^i$. It computes the determinant of multiplication
by $A_n$ modulo $X^{2d/3}+X^{d/3}+1$ by fraction-free elimination, independently
of the large rank calculation. It tests every $p\le n$ for (2) when the
valuation is odd (three occurrences), and both band identities whenever
applicable. The complete Python run took 53.01 s and 29,888 KiB peak RSS
on the test host. The local module build took 3.94 s and 1,106,720 KiB
with four direct and 3,149 transitive imports.

The first two graph nodes are `power-fibre-size` and
`power-fibre-parameters`. The applications `ternary-small-support` and
`ternary-three` are paper candidates and `ternary-full-rank` is a finite
experiment. The second matrix itself detects $V_n$, so this degree is
outside the residual premise. Independence above the degree has been
shown for ten columns only. To reach #871 one still needs a prime of odd
valuation in the **full** product for every residual composite root.
In particular a large prime in one of the ten columns can recur in lower
columns. No route or final theorem is selected here.

# Additive grids and all prime valuations at small decomposition index

Paper proof candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
(`odd-prime-witness`, `odd-composite-witness`), under
[#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
No zero hypothesis is used.

Let $1<d\mid n$, $N=\varphi(d)$, $z=\zeta_d$, $O=\mathbb Z[z]$,
$L=\operatorname{lcm}(1,\ldots,n)$,
$f_j(X)=\sum_{k=1}^j X^k/k$ and $A=L(1+f_n)$.
Set $a_h=A(z^h)$, $R_d=|N_{\mathbb Q(z)/\mathbb Q}(a_1)|$,
and write $\mathcal N$ for absolute ideal norm. All $a_h$ are nonzero.
Indeed, for $w^n=1$,
$$
 1+f_n(w)=1+\int_0^1(1-x^n)\frac{w}{1-xw}\,dx
$$
has real part at least $1-\log 2$, since the real part of the fraction
is at least $-1/(1+x)$ for $0\le x<1$.

**Consequence.** As $d\to\infty$, uniformly over multiples $n$ of $d$
and positive integer thresholds $K=o(\log d)$,
$$
 \sum_{\substack{p\nmid d\\N/\operatorname{ord}_d(p)\le K}}
 v_p(R_d)\log p=o(nN).                                           \tag{1}
$$
This includes primes exceeding $n$, all depths and all indices
in the indicated range simultaneously. In particular at $n=q^2$
this controls the **lower** layer $d=q$ for primes with order at
least $(q-1)/K$, even if $q-1$ has many distinct prime factors.

[PR #925, §3](https://github.com/porarrirr/yamamura-conjecture/blob/6459dc3bf962c5d6269a9a1c1fbf554ac56fbdcd/research/strategies/multilinear-harmonic-bands.md)
bounds intersections of fixed numbers of monomials at possibly different conductors.
[PR #1009, Theorem 1](https://github.com/porarrirr/yamamura-conjecture/blob/dbd7b31de9633278e2cae0765dd31cb4bf50d9bd/research/strategies/split-order-intersections.md)
controls a growing subgroup at the **top** of an odd prime-power tower,
using divisibility of the order modulo its base by an odd prime.
Here the modulus is the actual conductor $d$ and the condition is small
index in its whole unit group. The proof uses additive structure of dense
sets of shifts. It works for arbitrary conductors and gives a finite
estimate for arbitrary sets containing a grid. It gives no saving for
a sparse set solely from a large prime divisor of its order. In particular
an order dividing $q-1$ modulo $q^2$ has index at least $q$, outside (1)
at that conductor.

## A finite determinant bound

For $S\subseteq\mathbb Z/d\mathbb Z$ let $I=\sum_{h\in S}(a_h)$.
Suppose $S$ contains all $u_i+v_b$ for $1\le i,b\le t$ with the $u_i$
distinct and the $v_b$ distinct modulo $d$. Repetition among the sums is
allowed. Assume $1\le t<\sqrt n$ and that some prime $p_0\nmid n$,
$p_0>\sqrt n$, satisfies $\lfloor n/p_0\rfloor=t$. Define
$$
 M=\prod_{\substack{n/t<p\le n\\p\nmid n}}p^{t-\lfloor n/p\rfloor},
 \qquad C=L(1+f_n(1)).
$$
Then
$$
 (\mathcal N I)^t M^N
 \le |N_{\mathbb Q(z)/\mathbb Q}(D)|
 \le (t! C^t)^N,\qquad
 D=\det(a_{u_i+v_b})_{i,b=1}^t.                                   \tag{2}
$$

To prove this, at $p=p_0$ or $p\mid M$ let $j=\lfloor n/p\rfloor$.
Since $p^2>n$, the terms with index a multiple of $p$ give the reduction
$$
 a_{u_i+v_b}\equiv (L/p)\sum_{k=1}^j
             (z^{p u_i})^k (z^{p v_b})^k/k\pmod {pO}.
$$
The factor $L/p$ is a unit at $p$. At any prime over $p$, $z$ retains
order $d$ because $p\nmid d$ and $X^d-1$ is separable. When $j=t$
the matrix is a product of two square Vandermonde matrices with unit
row or column factors and an invertible diagonal. Thus $D$ is nonzero.
When $j<t$, the columns modulo $pO$ are combinations of $j$ fixed
columns. Lift these combinations and expand the determinant by
multilinearity. Each nonzero term uses at least $t-j$ columns from the
error in $pO^t$, so $D\in p^{t-j}O$.

Moreover $I$ is coprime to $pO$ in the latter case. Otherwise $f_j$
would vanish in a residue field at the $t$ distinct elements
$z^{p(u_1+v_b)}$, impossible since $1\le j<t<p$. Every determinant term
belongs to $I^t$. Coprimality gives $D\in M I^t$. Bounding all complex
entries by $C$ proves (2).

With $\theta(x)=\sum_{p\le x}\log p$, $\psi(n)=\log L$, the cost after
subtracting the forced divisibility satisfies
$$
 \log L-\frac{\log M}{t}
 \le \psi(n)-\theta(n)+\frac1t\sum_{b=1}^t\theta(n/b)+\log n .
$$
Indeed, a prime $p\le n$ occurs $\min(t,\lfloor n/p\rfloor)$ times in
the sum, and the omitted divisors of $n$ cost at most $\log n$.
The elementary estimate $\theta(x)=O(x)$ follows by summing over
dyadic ranges using $\prod_{r<p\le 2r}p\mid\binom{2r}r\le 4^r$
for integer $r$. Thus $\psi(n)-\theta(n)=O(\sqrt n\log n)$ by summing
over prime powers. From (2),
$$
 \frac{\log\mathcal N I}{N}
 \ll \sqrt n\log n+n\frac{\log(2t)}t .                           \tag{3}
$$

## Obtaining the grid and a prime for its determinant

Write $h=|S|$. A grid of side $r\le h$ exists if
$$
 d\left(\frac{h-r+1}{d}\right)^r\ge r.                          \tag{4}
$$
Choose $r$ distinct $u_i$ uniformly without replacement. Each candidate
$v$ has probability $\binom hr/\binom dr$ of working for all rows.
The expected number of working columns is at least the left side of (4).

If $h=d^{1-o(1)}$, take
$r=\lfloor\log d/(2\log(2d/h))\rfloor$. Eventually $r\to\infty$,
$r\le h/2$, and the left side of (4) is at least $\sqrt d$.
With $s=\lfloor r/4\rfloor$, Bertrand's postulate supplies a prime in
each of $(n/(2s),n/s]$ and $(n/(4s),n/(2s)]$ by applying it to the
floor of each lower endpoint. Both primes exceed $\sqrt n$ eventually,
so at least one does not divide $n$. Use it as $p_0$ and retain a subgrid
of side $t=\lfloor n/p_0\rfloor\in[s,4s)$. Consequently (3) gives
$\log\mathcal N I=o(nN)$ for every such dense set, including sets with
no group structure.

## Simultaneous indices

Let $G=(\mathbb Z/d\mathbb Z)^\times$ and $l=\operatorname{lcm}(1,\ldots,K)$.
If there is no prime in (1), the claim is immediate. Otherwise take
$S=G^l$. For each prime in (1), $G/\langle p\rangle$ has order at most
$K$, so $S\subseteq\langle p\rangle$. The image under the $l$-th power
map of any one of those cyclic subgroups has at least $N/(Kl)$ elements.
Since $\log l=O(K)$ and $N=d^{1-o(1)}$, this gives $|S|=d^{1-o(1)}$.
The latter estimate for $N$ follows already from
$d/N\le\prod_{i=1}^{\omega(d)}(i+1)/i=1+\omega(d)$ by ordering the
distinct prime factors.

For each prime ideal $P$ above a prime in (1), the Frobenius
$z\mapsto z^p$ fixes $P$, so $v_P(a_h)=v_P(a_1)$ for all $h\in S$.
Taking minima and then ideal norms gives
$v_p(\mathcal N I)=v_p(R_d)$ there. Applying (3) proves (1).

The same proof allows a possibly larger $K$ if
$$
             K\gcd(N,\operatorname{lcm}(1,\ldots,K))=d^{o(1)}.
$$
Indeed every index divides $N$, so replace $l$ by $\gcd(N,l)$ throughout.
For cyclic $G$ one needs only $\gcd(N,l)=d^{o(1)}$ because the image of
the full group has size $N/\gcd(N,l)$. The subgroup argument also
works if one prescribes any set of indices with small least common
multiple instead of the entire interval.

## Integer controls and unresolved step

Run `python3 Yamamura/Research/check_grids.py` (CPython 3.12.16,
standard library). The two controls use $n=q^2$, $d=q$, and the nonzero
squares for $S$. For $q=23$ the rows $(0,1,4)$ and columns $(2,8,12)$
give $t=3$ and $p_0=173$. The checker computes the determinant in the
cyclic polynomial ring, the norms by integral multiplication matrices,
and checks (2). Here $\mathcal N I=1$ because $1,2\in S$ and the norms
of $a_1$ and $a_1+a_2$ are coprime. The bit lengths of $R_d$, the absolute
determinant norm, $M$ and $t! C^t$ are respectively 16834, 50489, 864 and
2308. For $q=719$ the checker verifies only the ten-by-ten grid and
$p_0=51691$. Neither example establishes residual coverage.

The estimate controls total depths. For a square product at $q^2$ it
still allows every odd valuation to be matched, particularly at primes
$p\equiv1\pmod{q^2}$, whose lower index is $q-1$. Proving that at least
one odd valuation survives all layers remains open.

## Consequence for the split part of the lower layer

Suppose $n=q^2$ with $q$ an odd prime and $q-1=2^a l$ with $l$ an
odd prime and $a=o(\log q)$. The following estimates apply along
any such sequence and make no assertion of infinitude. Write
$N=q-1$, $A_0=A(\zeta_q)$ and
$$
 E=\mathcal N\big((A_0)((A_0)+(\overline{A_0}))^{-1}\big).
$$
Let $E_1$ retain just the prime powers in $E$ over $p\equiv1\pmod q$.
Then
$$
 \log E_1\ge (1/6-o(1))nN.                                      \tag{5}
$$
With the pair estimate of [#925 §3](https://github.com/porarrirr/yamamura-conjecture/blob/6459dc3bf962c5d6269a9a1c1fbf554ac56fbdcd/research/strategies/multilinear-harmonic-bands.md)
the constant becomes $1/2$. The following proof of (5) uses
the elementary Frobenius comparison from
[#897](https://github.com/porarrirr/yamamura-conjecture/pull/897)
and the prime number theorem.

First $q$ is a unit place for $A_0$, by the unique denominator $q^2$
of maximal $q$-order. If $p$ has even order modulo $q$, its
decomposition group contains conjugation. The exponent of $E$ at
$p$ is then zero. Every remaining nonsplit prime has order $l$ and
index $2^a$. Even when this exceeds the range of (1), take
$S$ to be the subgroup of order $l$ itself in (4), with grid side
$\asymp\log q/(1+a)$. By (3) and the ideal argument above,
$$
 0\le\log E-\log E_1\ll N\left(\sqrt n\log n+
     n\frac{(1+a)\log(2\log q/(1+a))}{\log q}\right)=o(nN).
$$

Put $b=A_0/\overline{A_0}$ and let $D$ be its denominator ideal.
Then $\mathcal N D=E$ by conjugation. Write $\sigma_2$ for the
automorphism raising $\zeta_q$ to its square. The difference
$b^2-\sigma_2 b$ is nonzero. Otherwise iterating gives a root of
unity of odd order. In the $q$-th cyclotomic field it would be a
$q$-th root of unity. Yet $b\equiv1\pmod{qO_{(q)}}$ by the same
maximal denominator, whereas every nontrivial $q$-th root $w$
has $v_q(1-w)=1/(q-1)$ in the normalization $v_q(q)=1$.
And $b=1$ is impossible since at each first-band prime
$n/2<p<n$, $b\equiv\zeta_q^{2p}\not\equiv1\pmod{p}$.
Such primes exist for large $q$.

At every first-band prime the difference vanishes modulo $p$.
The ideal $(b^2-\sigma_2 b)D^2\sigma_2D$ is integral, divisible
by all those rational primes and has norm at most $2^N E^3$ since
all absolute conjugates of $b$ are one. The prime number theorem
gives $3\log E\ge N(n/2-o(n))$, proving (5).
For the stronger constant apply #925 to the two individual variables
$A_0,\overline{A_0}$ and divide its log bound by the relative extension
degree from $\mathbb Q(\zeta_q)$ to $\mathbb Q(\zeta_n)$.
Here $\log R_q=(1+o(1))nN$ by the real-part bound and the prime
number theorem.

In particular let $0<\epsilon<1$ and $Y=q^{4-\epsilon}$.
The contribution to $\log E_1$ from primes $p$ with
$p\,v_p(E_1)\le Y$ is at most
$$
 Y\sum_{1\le k\le Y/q}\frac{\log(1+kq)}{1+kq}
 \ll (Y/q)\log^2 Y=o(nN).
$$
Thus (5) still holds after removing these primes. If $R_q R_{q^2}$
is square, at any retained prime $p$ the depth $v_p(E_1)$ must
either be even or match an odd upper depth. Indeed the inverse
common ideal removed from $A_0$ has even total exponent there,
by pairing the distinct conjugate places. This dichotomy is the
unresolved parity step even for $a=1$.

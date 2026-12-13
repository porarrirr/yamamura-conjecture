# A positive reciprocal-prime density without any full-digit probe

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#890](https://github.com/porarrirr/yamamura-conjecture/pull/890) and
the six-exponentials technique in [#892](https://github.com/porarrirr/yamamura-conjecture/pull/892).
This refutes universality of one selector, not Yamamura's conjecture.

For an odd prime root $q$, an odd prime $p$ is active if
$(p-1)p^a\le q^2<p^{a+1}$ for an integer $a\ge0$, and negative
if additionally $(q/p)=-1$, as required by the
[full-digit test](../strategies/full-digit-square-overlap.md).
Within strict-Q3 prime roots, take relative lower density using
weights $1/q$ up to $X$, not counting density.

* The relative lower density with **no negative active prime** is greater than $7/16$.
* The relative lower density with **no odd active prime at all** is greater than $73/5000$.
  The second assertion also holds within any fixed reduced root progression.

These obstructions precede the Wieferich, contact and square-overlap tests.
A root without a probe can have a different discriminant witness.

## Phase means and uniform tail

Let $u=\log q$. The event at $p$ is the upper interval of length
$w_p=\log(p/(p-1))/\log p$ in $2u/\log p$ modulo one. Strict
Q3 is $\big(\log_2(3/2),\log_2(7/4)\big)$ in $2u/\log2$
modulo one, of length $\delta$. The two-coordinate flow is
equidistributed since $2,p$ are multiplicatively independent.
By partial summation the same mean holds with weight $du/u$.
The Q3-conditioned digit mean is therefore $w_p$.

For any fixed finite set of bases and fixed reduced progression
modulo $M$, the prime number theorem for fixed progressions
converts reciprocal-prime mass on these phase windows to
$du/(\varphi(M)u)$. Indeed, subdivide each $[k,k+1]$ in $u$ at its
phase boundaries. There are boundedly many pieces per interval,
and partial summation of the PNT gives error $o(1/k)$ uniformly
over the endpoints of each piece. Thus the accumulated error is
$o(\log\log X)$. No independence of all the phases is assumed.

The tail is uniform in $X$. The cases $a=0,1$ are impossible for
odd primes: respectively $p=q^2+1$ would be even, or $p>q$ and
$p(p-1)\le q^2$. For $a\ge2$, put $b=p^{(a+1)/2}$. Each root
interval $[b\sqrt{1-1/p},b)$ has length $h\in[b/(2p),b/p]$.
For $p\ge17$, $\log h\ge (a+1)\log p/12$, and
[Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
with modulus one bounds its reciprocal-prime mass by
$O(1/[p(a+1)\log p])$. If the interval meets $q\le X$, then
$b\le2X$. The total tail for primes $p>P$ is therefore
$$
 O\!\left((1+\log\log X)\sum_{p>P}\frac1{p\log p}\right).
$$
The convergence is elementary: at most $2^{k+1}/k$ primes in
$(2^k,2^{k+1}]$ can divide $\binom{2^{k+1}}{2^k}<2^{2^{k+1}}$,
and they all do. This tail also suffices in a fixed progression,
whose normalizing mass is asymptotic to
$\delta\log\log X/\varphi(M)$.

Let $S=\sum_{p\text{ odd}}w_p$. On the same dyadic block,
$w_p\le3/(2k\,2^k)$ using $\log2\ge2/3$ and
$\log(p/(p-1))\le1/(p-1)$. Hence the sum above 1024 is at most
$\sum_{k\ge10}3/k^2\le1/3$. Below 1024 use
$$
 w_p\le
 \frac{(2p-1)/(2p(p-1))}{2k/3+2(p-x)/(p+x)},\qquad
 k=\lfloor\log_2p\rfloor,\quad x=2^k .
$$
The numerator is the trapezoid bound for integrating $1/t$,
and the denominator uses $\log y\ge2(y-1)/(y+1)$ for $y\ge1$.
Exact rational arithmetic on 171 odd primes gives a sum below
$91/100$, hence $S<91/100+1/3<5/4$.

## No negative probe

At a fixed phase with $K$ active primes from a finite bank, CRT
gives a fraction $2^{-K}$ of reduced residue classes in their
product with all corresponding Legendre symbols positive. The
fixed-progression phase argument justifies averaging that fraction
over prime reciprocal mass. For integer $K\ge0$,
$2^{-K}\ge(3-K)/4$. The Q3-conditioned mean of $K$ is the sum of
the single-base means, irrespective of phase correlations. Passing
to the limit by the uniform tail, the lower density of no negative
probe is at least $(3-S)/4>7/16$.

## No full digit

By the [Six Exponentials Theorem, Theorem 2.1](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/DION2005proceedings.pdf#page=4)
at most one prime $r\ge5$ has
$1/\log r=A/\log2+B/\log3$ with rational $A,B$. Indeed $A\ne0$,
and for $\alpha=\log3/\log2$ such a relation would make
$\exp(\alpha\log r)=3^{1/A}r^{-B/A}$ algebraic. For two distinct
$r,s$ this supplies six algebraic exponentials for the independent
rows $1,\alpha$ and independent columns $\log2,\log r,\log s$,
a contradiction. Thus for every nonexceptional $p\ge5$ the
three-coordinate flow (Q3, digit at 3, digit at $p$) is equidistributed.
Conditioned on Q3, the two digits intersect with mean $w_3w_p$.

Take the union of the digit at 3 and the other digit events
restricted to the complement of the digit at 3. At most one
exception incurs no intersection deduction, and its mean is
at most $w_5$ since $w_p$ decreases. The upper bound is
$S-w_3(S-w_3-w_5)$. Since it increases in $S$, the complement has
lower density greater than
$$
 1-5/4+(9/25)(5/4-3/8-7/50)=73/5000.
$$
Here $9/25<w_3<3/8$ and $w_5<7/50$ are checked by integer powers
or rational log bounds. The same estimates hold inside a fixed
reduced progression.

To combine this with any fixed finite odd probe bank, require
$q\equiv1$ modulo the lcm of $p$ and $p^f-1$ over its primes
and $1\le f\le p-2$, as in #890. Every nonzero root $z$ of the
leading-digit polynomial at a bank prime then satisfies $z^q=z$.
Both primitive cyclotomic factors evaluate to 1 at such $z$:
geometric summation handles $z\ne1$, and $q\equiv1\pmod p$
handles $z=1$. The resultant units in both layers are therefore
squares at each bank prime. This gives no assertion that all
Band-2 probes fail, and no residual root is inferred.

### A growing bank, still no assertion of residuality

For any fixed $A>0$, set $Y=A(\log\log X)^{1/3}$ and take the
same lcm modulus $M$ for all odd primes up to $Y$. Summing over
the powers for each prime gives $\log M\ll Y^2\sum_{p\le Y}\log p
\ll Y^3$ by the same binomial bound. Thus $M\le(\log X)^C$
for fixed $C=C(A)$. Restrict to roots
$\exp(\sqrt{\log X})\le q\le X$, $q\equiv1\pmod M$.
Here $M\le(\log q)^{2C}$. Siegel–Walfisz provides the
fixed-phase PNT approximation uniformly (use an error
$O(q/(\log q)^B)$ with $B>2C+2$ on each phase piece).
The Q3 normalizing mass is
$\sim \delta\log\log X/(2\varphi(M))$. At the upper-digit
intervals that meet this range, $h\ge b^{1/3}/2\gg M$ and
$\log(h/M)\gg\log b$ uniformly, so Brun–Titchmarsh in the
progression gives the previous tail bound divided by $\varphi(M)$.
The fixed finite phase means on this truncated interval are unchanged
to relative $o(1)$ by subtracting the two logarithmically weighted
asymptotics. Therefore the positive relative lower bound for no digit
persists. In particular there are infinitely many strict-Q3 prime
roots with no odd full digit and both norms square units at every odd
prime at most $A(\log\log q)^{1/3}$. This is not a statement that the
much larger set of residual Band-2 conditions all holds.

## Exact controls

At $q=58,118,041$ there is no odd full digit; at $q=58,118,449$
there is only $p=150,041$, $a=2$, with positive $(q/p)$.
Both are prime roots in strict Q3. Different genuine Band-2
witnesses $(p,e)=(149,7)$ and $(337,6)$ certify the
whole-product nonsquareness. They are not residual.

Run: python3 Yamamura/Research/check_full_digit_obstruction.py

An active base at a fixed exponent must be one more than the integer
floor of the $(a+1)$-st root of $q^2$, since
$(p-1)^{a+1}\le q^2<p^{a+1}$. This checks all possibilities. The
uniqueness, exponent restrictions and affine bound are checked in
FullDigitProbeBounds.lean; the analytic density is a paper argument.

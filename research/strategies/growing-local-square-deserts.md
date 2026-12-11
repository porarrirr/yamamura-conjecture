# Growing local-square deserts in every large third quartile

## Result and scope

Let $N=2^K$, let $I=[\sqrt{3N/2},\sqrt{7N/4})$, and let $J\subset I$
be a real root interval of length $H$. For every fixed $\epsilon>0$
there is $c_\epsilon>0$ such that, uniformly for sufficiently large
$H$, at least $\gg_\epsilon H^{1-\epsilon}$ odd integers $s$ in $J$
satisfy
$$
 \operatorname{disc}(F_{s^2})\in(\mathbb Q_p^\times)^2
 \qquad\text{for every prime }p\le c_\epsilon\sqrt{\log H}.
$$
After removal of its explicit square scale the discriminant has
leading residue **exactly 1** at every odd prime in this range
(and is 1 mod 8 at 2). Thus the obstruction is to all small local
witnesses, not only to odd valuations or to a particular band.

For every fixed $\gamma>32/37$ the prime-root version holds for
$H\ge T^\gamma$, where $T=\sqrt N$: at least
$\gg_{\epsilon,\gamma} H/(T^\epsilon\log T)$ prime roots $s$ in
each such window have all local squares through
$c_{\epsilon,\gamma}\sqrt{\log N}$. Both statements are existence
and counting results, not density-one statements, and not evidence
that any of these rational discriminants is itself a square.
This differs from #573: that PR forces entire recurring blocks
for a fixed prime bank, whereas the present result constructs
members of **every sufficiently large block** against a growing bank.
It complements #576, which has a much larger cutoff for the
odd-valuation-only obstruction on many prime-square degrees.

## Common harmonic cell

For $p$ odd, write $p^e\le n<p^{e+1}$ and
$b=\lfloor n/p^e\rfloor$. In the strict third-quarter interval, the
ratio between upper and lower endpoints is less than 2. Therefore
at most one power of an odd $p$ is inside, and at most $2p$ cuts
are needed to fix the pair $(e,b)$ on every cell for that prime.
Pull the cuts back by the increasing real map $s\mapsto s^2$.
The union over $p\le Y$ has $O(Y^2)$ cuts, so it leaves an open
subinterval of $J$ of length $\gg H/Y^2$ with all these pairs
fixed. For the asymptotic applications $Y\ll\sqrt{\log H}$, so
every such odd prime is below $n$ and $e\ge1$ in this interval.

In the finite field of $p$ elements put
$$
 H_b(X)=\sum_{j=1}^b X^j/j .
$$
For each distinct irreducible factor $f\ne X$ of $H_b$, put
$d_f=\deg f$. The single modulus
$$
 M=\operatorname{lcm}\left(
  2,\ \left\{p,\ p-1,\ p^{d_f}-1:
           3\le p\le Y,\ p\text{ prime},\ f\mid H_b,\ f\ne X\right\}
                         \right)
$$
includes $p$ and $p-1$ even when $H_b=X$. A field containing
a nonzero root of $f$ has $p^{d_f}$ elements; that root's
multiplicative order divides $p^{d_f}-1$. The **distinct**
degree sum is at most $b-1$ because $X$ is already a factor.
Counting each modulus at most once per factor gives
$$
 \log M\le \log 2+\sum_{3\le p\le Y}(b+1)\log p
 \le \log 2+3Y^2.
$$
The last bound uses $b+1\le p$ and $\sum_{p\le Y}\log p\le3Y$.
For example, the latter follows by summing the bound
$\prod_{m<p\le2m}p\le {2m\choose m}\le4^m$ over dyadic intervals
and taking the first dyadic endpoint at least $Y$.
This is the benefit of fixing the actual digit on an interval:
one does not pay for all digits or an exponent that is a common
multiple of every possible finite-field degree.

## Exact local-square argument

Take $s\equiv1\pmod M$ in that cell and put $n=s^2$. With
$S_n(X)=\sum_{j=0}^{n-1}X^j$, the polynomial $p^e F_n$ reduces to
$H_b(X)^{p^e}$ modulo $p$. At each root $u$ of $H_b$,
$S_n(u)=1$. For $u=0$ this is literal; for $u=1$ it is
$n\equiv1\pmod p$; for the other roots it follows from
$u^{n-1}=1$ and the geometric sum identity. Repeated factors
cause no problem, because they repeat the same nonzero unit.
The normalized resultant is therefore $b^{1-n}=1$ modulo $p$,
since $p-1\mid n-1$. The discriminant identity for odd squares is
$\operatorname{disc}(F_n)=n\operatorname{Res}(S_n,F_n)$:
the derivative is $S_n$, the leading coefficient is $1/n$,
and the sign is positive. Its valuation at $p$ is exactly
$-e(n-1)$ and its unit is 1 modulo $p$ after scaling by
$p^{e(n-1)}$; that scale is a square. This uses the actual
truncated polynomial and needs no assumption about Galois groups.

At 2, independently, for $K\ge3$ put $W=2^{K-2}$. Only the first
six positive indices $iW$ survive in $2^K F_n$ modulo 8. The
surviving polynomial is $P(X^W)$ with
$$
 P(X)=4X+2X^2+4X^3+X^4+4X^5+6X^6.
$$
Since $n$ is odd, raising the nonidentity $n$th roots to $W$
permutes them. The norm of $X^4$ on these roots is 1, leaving
the norm of $1+2A(X)$, where
$A=2X^{-3}+X^{-2}+2X^{-1}+2X+3X^2$. The trace of $A$ is $-10$,
using $\sum_{\zeta\ne1,\zeta^n=1}\zeta^j=-1$ for nonzero $|j|<n$.
Its second elementary symmetric sum modulo 2 can be computed
using $B=X^{-2}+X^2$. The trace of $B$ is $-2$ and of $B^2$
is $2n-4$, so this second sum is $4-n$ modulo 2. Expanding the
norm gives $1+2(-10)+4(4-n)=1$ modulo 8 for odd $n$.
These congruences descend from algebraic integers to rational
integers. The degree multiplier $n$ and the scale
$2^{K(n-1)}$ are squares. Thus the dyadic place is locally square
as well. This also independently recovers the applicable
fingerprint from #566 and #573.

## Counts and prime roots

For integer roots, choose $Y=\lfloor c_\epsilon\sqrt{\log H}\rfloor$
with $3c_\epsilon^2<\min(1/4,\epsilon/2)$. The reduced class
$1\bmod M$ in the common cell contributes
$\gg H/(Y^2 M)\gg_\epsilon H^{1-\epsilon}$ roots by elementary
lattice counting. Since $2\mid M$, they are odd automatically.
An example of a forbidden universal selector is one that examines
only primes at most $c\sqrt{\log N}$, with the sufficiently small
constant from the whole-block case of this theorem.

For prime roots take $Y=\lfloor c_{\epsilon,\gamma}\sqrt{\log N}\rfloor$.
The common cell has length $h\gg H/Y^2$, right endpoint $x\asymp T$,
so $h\ge x^{\gamma_1}$ for any fixed $32/37<\gamma_1<\gamma$ once
large. Use [Thorner and Zaman, Theorem 1.1 and equations (1.2),
(1.7)](https://arxiv.org/pdf/2108.10878), also used in #611.
In their exceptional-zero case retain the relative main term:
$\lambda\gg M^{-1/2}$ by the effective zero bound and
$h\ge x^{1/2}$. Consequently $\lambda h/\varphi(M)\gg h/M^{3/2}$.
The choice of $c$ makes $M\le x^\eta$ for an arbitrarily small
fixed $\eta>0$. Take $\gamma_1-3\eta/2>32/37$ with fixed slack.
The relative error is smaller than one half for small enough
$\eta$, since the terms besides $\log M$ in the error denominator
are $o(\log x)$ uniformly here. Thus the reduced class 1 has
$\gg h/(M^{3/2}\log T)$ prime roots in the cell even when it is
the disadvantaged exceptional class. Shrinking $c$ once more
absorbs $M^{3/2}Y^2$ into $T^\epsilon$. No distribution of the
roots inside individual finite fields is assumed.

## Reproduction and limit

~~~
python3 Yamamura/Research/check_growing_local_deserts.py
python3 Yamamura/Research/check_growing_local_deserts.py --k 4096 --through 101
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

The exact checker uses Python 3.12 and python-flint 0.9. It
certifies an explicitly reconstructible root via prime trial
division, exact band bounds, factor reconstruction, independent
full-radical order checks, and exact congruences. At the rescue
prime it independently evaluates the resultant after reducing
$X^n-1$ modulo $H_b(X)(X-1)$ before dividing. It compares 180
dense normalized source resultants and separate integer dyadic
resultants. The Lean module checks the geometric and scalar
steps, the dyadic trace arithmetic and the exact rescue Euler
values. It does not formalize the analytic counting or the
full local-to-global link.

Remaining: produce a nonsquare witness for every prescribed
odd-square degree, including those that defeat the growing prime bank.

### Exact run

- K=250,000: all 168 primes through 997 are locally square.
  The modulus has 65,401 bits, the root has 125,001 bits, and
  the chosen cell contains at least 2^59,585 certified lattice
  points. The reconstructed root's unsigned big-endian SHA-256
  is 8d06b953c1f39f09590bc4f4a7d1a581e3eb1877be4dad751aa6958de87a1a4a.
  At p=4259 the actual harmonic digit is 2 at depth 20,736 and
  the normalized full resultant is 3011, a nonsquare; this
  proves this specific rational discriminant is not a square.
  It does not identify the least witness greater than 997.
- K=4096: all 26 primes through 101 are locally square. The
  checker also evaluates the normalized resultants directly at
  all 25 odd prefix primes and reproduces 1 each time. The
  rescue is p=2659, normalized residue 2006.
- Both runs independently compare 180 dense source resultants
  and 15 integer dyadic controls. Main run approximately 9.55 s
  and 64,612 KiB on Python 3.12.16, python-flint 0.9.0,
  SymPy 1.14.0.
- Lean/Mathlib 4.36 ordinary verifier passed with 4,204 build
  jobs; both kernel replays, eight tests and import/axiom audit.
  Research imports: 4 direct / 3,280 transitive.

## Lean verification status

`Yamamura.Research.GrowingLocalDeserts` compiles under Lean 4.36 and is kernel-checked: root-period and identity-root algebra, geometric evaluation to 1 at harmonic roots, square scaling, dyadic modulo-8 arithmetic, and the K=250000 anchor residues behind the growing local-square desert construction. Registered as graph node `growing-local-deserts-input`. The analytic count, local-field linkage, and integer reconstruction remain unformalized.

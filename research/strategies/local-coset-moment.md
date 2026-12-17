# A local second moment of short fractions at odd square degrees

[Task #871](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7801198251) ·
[Lean](../../Yamamura/Research/LocalCosetMoment.lean) ·
[Integer checks](../../Yamamura/Research/check_local_coset_moment.py)

## 1. Claim and scope

Let $m>1$ be odd with **at most two distinct prime factors**, $n=m^2$,
$1\le Y\le\sqrt m$, $1\le C\le m$. Count the positive integers $x$ for
which at least one divisor $d>1$ of $n$ satisfies

$$
 D=n/d\le Y,\qquad (x,d)=1,\qquad x\,\mathrm{ord}_d(x)\le Cn .
$$

The paper claim is the uniform bound

$$
 m^{o(1)}\left(C(mY)^{2/3} + C^{1/2}m^{7/10}\right).                 \tag{1}
$$

[Section 9](#9-a-bound-without-a-restriction-on-the-number-of-primes)
gives a second estimate, with **no bound on the number of prime
factors**, using the index $K=\varphi(n)/\lambda(n)$ of a largest
cyclic subgroup. At $Y=C=1$ its exponent is $2/3$ if $K=m^{o(1)}$.
[Section 8](#8-a-pointwise-test-of-the-mixed-case) tests the actual
odd valuations and square classes at one mixed example.

In particular the set of **all primes** $p\le n$ dividing any one of
$R_d(n)=\operatorname{Res}(\Phi_d,L_nF_n)$ in this range has the bound
(1) at $C=1$. Here $F_n=1+\sum_{i=1}^n X^i/i$ and
$L_n=\operatorname{lcm}(1,\ldots,n)$. This includes even valuations.
Indeed, omit the at most two primes dividing $m$. With
$p^e\le n<p^{e+1}$ put $b=\lfloor n/p^e\rfloor$. Modulo $p$ only indices
divisible by $p^e$ survive, so $L_nF_n$ reduces to a nonzero scalar times
$(\sum_{i=1}^b X^i/i)^{p^e}$. The monic cyclotomic polynomial has a common
root, necessarily of order $d$ since $p\nmid d$. Its degree over the prime
field is $\mathrm{ord}_d(p)$, at most $b-1$ after removing $X$.
In particular $p\,\mathrm{ord}_d(p)<n$.

For the largest conductor this changes the exponent $13/16$ in
[#1007 §5](https://github.com/porarrirr/yamamura-conjecture/blob/2ee3d3cd71fcf8a859dcefb2a858d1a2376d0500/research/strategies/compressed-fourier.md)
to $7/10$. For $C=1$, the main term of §7 there already suffices
once $Y\ge m^{5/16}$. We keep that main term throughout and reach it
for $Y\ge m^{1/20}$. The endpoint $Y=\sqrt m$ still gives no saving
against $m$, consistent with the obstruction in
[#1008](https://github.com/porarrirr/yamamura-conjecture/pull/1008).
For a prime root one should use the stronger separate prime count of
[#989](https://github.com/porarrirr/yamamura-conjecture/pull/989).
No zero hypothesis is used. Write $\lesssim$ for an upper bound up
to a factor $O_\epsilon(m^\epsilon)$ for every fixed $\epsilon>0$.

## 2. Short ratios in one local group

Let $r\mid m$ be prime, $S$ the subgroup of order $f\mid r-1$ modulo
$r^2$. For a positive integer $H$ let $R(H)$ count ordered pairs
$1\le a,b\le H$ prime to $r$ with $a/b\bmod r^2\in S$.
Write $K(H)$ for the count with $\gcd(a,b)=1$ and put

$$
 L=\max_{1\le h\le r} K(h)/h,\qquad L_0=1+f^{3/4}r^{-1/2}.
$$

For $1\le H\le m^2$ we will use

$$
 \frac{R(H)}{H}\lesssim
 \min\left(L_0+\frac{fH}{r^2},\quad L_0^{1/2}+\frac{\sqrt f H}{r}\right).
                                                                    \tag{2}
$$

The second expression matters for a short interval in the mixed case in §5.
Only the elementary factorization bound $\tau(a)\ll_\epsilon a^\epsilon$
and logarithms are suppressed.

For a fixed residue, distinct reduced fractions at height at most $h$
have nonzero cross determinant divisible by $r^2$. In each orientation
(use the fraction or its reciprocal in $[0,1]$) the spacing is at least
$r^2/h^2$. Thus
$K(h)\le 2f(1+\lfloor h^2/r^2\rfloor)$.
For $h>r$ this is at most $4fh^2/r^2$. Splitting pairs by the gcd gives
for any $U\le m^4$

$$
 R(U)\le\sum_{j\le U}K(\lfloor U/j\rfloor)
 \le \left(\sum_{j\le U}1/j\right)U\left(L+4fU/r^2\right).            \tag{3}
$$

Multiplying any two pairs gives another pair with **unreduced**
coordinates bounded by $H^2$. For fixed product $(u,v)$ the first
two coordinates are divisors of $u,v$ and recover the second pair.
In particular

$$
 K(H)^2\le R(H)^2\le \max_{1\le z\le H^2}\tau(z)^2\,R(H^2).           \tag{4}
$$

Choose $h$ attaining $L$. Equations (3)–(4) imply
$L^2\lesssim L+f h^2/r^2$. Since $hL\le4f$, either $L\lesssim1$ or
$L^4\lesssim f^3/r^2$. This proves $L\lesssim L_0$. Apply (3) at $H$
and separately (4) followed by (3) at $H^2$ to obtain (2).
The latter uses the **global** maximum $L$ even when $H<r$.

The Lean theorem `density` gives the finite version of (3) and the
dichotomy $L\le2B$ or $r^2 L^4\le128 B f^3$ for the exhibited bound
$L$, with $B$ the harmonic sum through $r^2$ times a squared divisor
bound through $r^2$. The inputs are positive $r$, a finite residue
set closed under multiplication modulo $r^2$, and those two numerical
bounds. `square_pairs` gives (4) for any length with a divisor bound
through its square. The connection to Fourier sums below is on paper.

## 3. Local estimates in the frequency variable

For a unit $c\bmod r^2$ write $T(h)=\sum_{u\in S} e(chu/r^2)$ where
$e(z)=\exp(2\pi i z)$. Put $J(H)=H^{-1}\sum_{1\le h\le H}|T(h)|^2$.
We claim

$$
 J(H)^{1/2}\lesssim
 \min\left(f,\;
 r^{3/4} f^{1/8}
 \left[\min\left(\frac{L_0}H+\frac{f}{r^2},
             \frac{\sqrt{L_0}}H+\frac{\sqrt f}r\right)\right]^{1/4}
 \right).                                                        \tag{5}
$$

Here is the analytic input. For an additive difference count
$\nu_U(a)=\#\{(u,v)\in U^2:u-v=a\}$ in $\mathbb Z/r^2$ put
$E_j(U)=\sum_a\nu_U(a)^j$. For the full group $\Gamma$ of
$(r-1)$-st roots in the units, the nonzero $r$-th powers,
[Shkredov, Corollary 7](https://arxiv.org/pdf/1208.6124#page=5)
gives $E_3(\Gamma)\ll r^3\log r$.
For a subgroup $U$ divide a pair by its second coordinate to get
$E_{j+1}(U)=|U|\sum_{x\in U}\nu_U(x-1)^j$.
Cauchy–Schwarz and $S\subseteq\Gamma$ give
$E_2(S)^2\le f^3 E_3(\Gamma)/(r-1)$, as in #1007 §3.
The fourth moment of $T$ over all residues is $r^2 E_2(S)$ by
orthogonality. On units $T$ is constant on each coset $V$ of $S$, so

$$
 \sum_V |T(V)|^4\lesssim r^3 f^{1/2}.
$$

Let $\lambda_V$ count $h\le H$ in $V$. The identity
$\sum_V\lambda_V^2=R(H)$ includes all common factors allowed in (2).
By Cauchy–Schwarz the unit part of $H J(H)$ is
$\lesssim R(H)^{1/2}r^{3/2}f^{1/4}$. For $r\mid h$ but $r^2\nmid h$
the sum is bounded by $\sqrt r$ since $S$ reduces injectively to a
subgroup modulo $r$. Indeed, average the multiplicative characters
trivial on that subgroup and use the prime Gauss sum bound. Multiples
of $r^2$ cost $f$ each. These two sets add at most $1+f^2/r^2$ to
$J(H)$ and are absorbed by the displayed bound (5). This proves (5).
The same Gauss sum argument at modulus $s$ prime gives a root mean
square $\ll\min(g,\sqrt s)$ for a subgroup of size $g$, including
frequencies divisible by $s$.

For a real $Z\ge1$ define $B_r(f,Z)$ by the right hand side of (5)
with $H$ replaced by $Z$. It is nonincreasing in $Z$ and for
$0<H<Z$ it grows by at most $(Z/H)^{1/4}$ on replacing $Z$ by $H$.
One useful consequence is

$$
 B_r(f,Z)\ll r^{11/16}\max(1,f/Z)^{1/4}.                           \tag{6}
$$

For $f^3\le r^2$ use the trivial $f$. Otherwise $L_0\le2 f^{3/4}/\sqrt r$.
Using the first expression of the inner minimum at $Z=f$ gives terms
$r^{5/8} f^{1/16}$ and $r^{1/4} f^{3/8}$, both at most $r^{11/16}$.


## 4. Reduction to at most two local estimates

Fix $d$ and $D=n/d$. At a prime $s^a\parallel m$ write $s^e\parallel d$,
allowing $e=0$. For a unit $x$ modulo $d$ and $e>0$ let
$g_s=\mathrm{ord}_s(x)$ and $j_s$ be the largest $j\le e$ with
$x^{g_s}=1\bmod s^j$. Put $b_s=s^{e-j_s}$. If $e=0$ set
$(g_s,j_s,b_s)=(1,0,1)$. The local order is $g_s b_s$ by the binomial
expansion at odd primes. Put

$$
 B=\prod_s b_s,\quad Q=d/B,\quad G=\prod_s g_s,\quad
 F=\mathrm{lcm}_s(g_sb_s),\quad t=F/B .
$$

The $b_s$ are pairwise coprime, so $t$ is an integer.
The class is contained in the product of the $g_s$-th roots of unity
modulo $s^{j_s}$, of cardinality $G$ modulo $Q$. Each root modulo $s$
lifts uniquely, since $g_s\mid s-1$. The upper end of the interval
is $Cn/F=CDQ/t$. There are $m^{o(1)}$ choices for $d$, the local
orders and the lifting indices, by the divisor bound.

The main term $CDG/t$ is at most $C(mD)^{2/3}$. For one prime factor
$G=t$. For two primes $s<r$ with $m=s^a r^b$, $g_s\mid t$ and
$g_r\mid t b_s$. Thus $G/t\le g_r$ and $G/t\le g_s b_s$.
If $r\mid D$, then $G/t\le r\le D$ and $D^4\le m^2$.
Otherwise $g_s b_s\le s^{2a}/D$, $g_r\le r^b$.
In both cases $D(G/t)^3\le m^2$ as needed.

If $t\le CD$, rounding the number of periods up costs at most twice
the main term. Otherwise put $Z=t/(CD)>1$. Fourier inversion for
$1\le x\le\lfloor Q/Z\rfloor$ has constant term at most $G/Z$.
A nonzero frequency $h$ with $|h|\le Q/2$ has normalized interval
coefficient bounded by $\min(1/Z,1/|h|)$ by the geometric sum formula.
By CRT the subgroup sum factors into local sums with unit multipliers.
On $H/2<h\le H$ use Cauchy–Schwarz on **the two separate local sums**,
enlarging each second moment to $[1,H]$. A single factor can be paired
with 1. Up to $m^{o(1)}$, the resulting total error over all frequencies
is at most the product of these local bounds:

| local exponent | bound |
|---|---|
| $j_s=0$ | $1$ |
| $j_s=1$ | $\min(g_s,\sqrt s)$ |
| $j_s=2$ | $B_s(g_s,Z)$ |
| $j_s\ge3$ | $g_s\le s$ |

Indeed for $H<Z$ the two losses of at most $(Z/H)^{1/4}$ are absorbed
by $H/Z$. The negative frequencies are conjugates. There are only
logarithmically many blocks and we may take $H\le Q\le m^2$.
In estimating this product, replace $Z$ by $t/D$ at cost at most
$C^{1/2}$, using the same scaling. This accounts for $C$ in the error
term of (1).

## 5. Paying for the lifting indices

We now bound the product at $t/D$ by
$\ll m^{7/10}+(mD)^{2/3}$. A factor $s^a$ with $a\ge2$ always costs
at most $s\le s^{a/2}$. If no prime of exponent one in $m$ has
local index two, the table already gives $\le\sqrt m$.

**Two primes of exponent one with both indices two.**
Here $D=B=1$, both $g_s,g_r$ divide $t$, and (6) gives $m^{11/16}$.
A single prime of exponent one and index two gives the same bound.

**One prime of exponent one with index two.**
Denote it by $r$, with $f=g_r$. Write the other prime power as
$s^a$ without imposing an order on $s,r$. Set $g=g_s$, $j=j_s$.
Here $g\mid t$, $f\mid tb_s$, $D b_s=s^{2a-j}$. By (6) the factor
at $r$ is at most $O(r^{11/16}s^{(2a-j)/4})$.

* If $j=0$, the cost at $s$ is one, so this suffices.
* If $j=1$ and $a\ge2$, the combined cost is
  $\ll r^{11/16}s^{a/2+1/4}\le m^{7/10}$.
* If $j\ge3$, it is $\ll r^{11/16}s^{1+a/2-j/4}\le m^{7/10}$.
* If $j=2$ and $a\ge3$, the cost is
  $\ll r^{11/16}s^{(a+1)/2}\le m^{7/10}$.
  For $a=2$ this last bound $r^{11/16}s^{3/2}$ suffices when $r\ge s^8$.
  For $r<s^8$ and $D\ge s$ it is at most $(mD)^{2/3}$.
  For $a=2,D=1$ the factor at $s$ is at most $O(s^{11/16})$ by
  $g\mid t$ and (6), so the product costs $\ll r^{11/16}s^{19/16}$.

It remains to handle $a=j=1$. If $D=s$ then $b_s=1$ and the
factor at $s$ still has index one. In particular **$f\le s(t/D)$,
but $g$ need not be at most $t/D$**. For this case, (6) and the
bound $\sqrt s$ give $\ll r^{11/16}s^{3/4}$. This suffices for
$r\ge s^4$, and for $r<s^4$ it is at most $(mD)^{2/3}$.

Finally let $a=j=1,D=1$. If $s>r$, then $s\nmid f$ so $f\mid t$
and (6) suffices. Take $s<r$ and put $u=\min(g,\sqrt s)$, so
$u\le t$, $f\le st$. If $f^3\le r^2$, the trivial bound $uf$ suffices.
Otherwise apply (5) at $H=t$. Use
$\min(A+B,C'+D')\le B+C'+\min(A,D')$ for nonnegative terms.
It suffices to bound these three contributions:

1. $u r^{1/4}f^{3/8}\le\sqrt{s}\,r^{5/8}$.
2. $u r^{11/16} f^{7/32} t^{-1/4}$.
   Since $t\ge (f/s)^{7/8}u^{1/8}$, this is at most
   $r^{11/16}s^{45/64}\le (rs)^{7/10}$ using $s<r$.
3. $u\min(r^{5/8} f^{5/16} t^{-1/4}, r^{1/2} f^{1/4})$.
   This is at most $\min(r^{11/16}s^{3/4},r^{3/4}s^{1/2})$.
   Use the first bound for $s\le r^{1/4}$ and the second otherwise.
   They meet exactly at $(rs)^{7/10}$.

This proves (1) since $C^{1/2}\le C$ and there are $m^{o(1)}$ classes.
In particular the mixed case needs both estimates in (2).

## 6. What this leaves open

For a fixed degree write $U$ for the product over $D\le Y$,
$V$ for the remaining nontrivial conductors. If the entire product
is a square, every prime with odd valuation in $V$ also divides $U$.
Hence through $n$ their number is at most (1) with $C=1$.
For example with $Y\le m^{1/20}$, a lower bound
$m^{7/10+\epsilon}$ at any fixed $\epsilon>0$ for the number of
such primes in $V$ would force a mismatch for large $m$.
The mismatch gives the nonsquare discriminant by
[the conductor product theorem](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
and then the symmetric group at odd square degree.

We have no such lower bound at a prescribed residual root. A lower
bound on the total over all primes does not place them below the
degree. The issue remains open if there is no odd valuation in either
product, or the odd valuations match, including above the degree.

## 7. Verification boundary

The finite count of §2 is the Lean part. Sections 1, 3–6 and 9, the
identification of the coset statistic and the asymptotic estimates
are paper arguments. No analytic hypothesis is added to Lean.

~~~sh
lake build Yamamura.Research.LocalCosetMoment
python3 Yamamura/Research/check_local_coset_moment.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/local-moment.json
~~~

With CPython 3.12.16, the integer script checks all 107 subgroups
at odd $r\le67$ of order $f\mid r-1$, covering 180,987 lengths
through $r^2$. For all 3,899 lengths through $r$ it also checks
the pair count directly and the product and gcd inequalities.
It checks the three terms of the final mixed estimate at all 19,580
local order pairs with odd primes $s<r\le113$, and the main-term and
partition inequalities for 84,634 unit representatives in 1,489
classes for odd $3\le m\le81$ with at most two prime factors and
$D\le\sqrt m$. For §9 the same script checks 194 CRT groups over 553,186 lengths
(all local order divisors at $P=15,21,33,35,39,55,77,105$ through
$P^2$, and at $P=1155$ through $P$), and the divisibilities and
frequency factors for 16,376 local tuples and 310,064 patterns at
$m=105,165,315,1155$. These checks concern the auxiliary bounds. They do
not certify additional residual roots.

## 8. A pointwise test of the mixed case

This is an independent finite check of how much the order count
can overestimate the **odd** support. In the $a=j=1,D=1$ case
one can have $s\mid f$. Take

$$
 s=17,\quad q=1253377,\quad m=sq=21307409,\quad n=m^2=454005678293281.
$$

The conductors with $n/d\le\sqrt m$ are exactly
$d=q^2 z$ for $z=1,17,289$. The prime $565561318417$ has order
$153$ at all three, with order $17$ at $289$. It passes the local
degree test at all three ($b=802$). Yet **none of the three has
any odd valuation at a prime $\le n$**, and the three classes on
primes **above** $n$ are linearly independent over $\mathbb F_2$.
This tests an obstruction to relying on small primes at these
conductors. It does not give a residual root: the top bits of $n$
are $110$, but $107$ detects $n$ in the second band.

### Exhaustion through the degree

Write $H_b=\sum_{i=1}^b X^i/i$. As in §1 we have $b<p$ and also
$b<m$ (use $b<p$ for $p\le m$, $b\le n/p$ otherwise). For
$p\nmid n$ the valuation of $R_d$ is a multiple of
$F=\mathrm{ord}_d(p)$: this resultant is the norm of $L_n F_n(\zeta_d)$,
and every prime ideal above $p$ in the cyclotomic field has residue
degree $F$. Hence only odd $F\le b-1$ need testing. For $p=2$ we have
$b=1$, for $p=17$ the reductions of primitive $d$-th roots have
order divisible by $q$ and no $17^i$ for $1\le i\le16$ equals $1$
modulo $q$. For $p=q$, $b=289$, and the code checks
$\gcd(H_{289}/X,X^{289}-1)=1$ modulo $q$, covering all $z$.

We justify removing the possible factor $q$ from $F$ in this
particular example (compare [#1005](https://github.com/porarrirr/yamamura-conjecture/pull/1005)
and [#1011](https://github.com/porarrirr/yamamura-conjecture/pull/1011)).
If $q\mid F$, then $\mathrm{ord}_{d/q}(p)=F/q$ since
$q\nmid\varphi(qz)$. A primitive $d$-th root $x$ with $H_b(x)=0$
therefore has minimal polynomial $X^q-y$ over $\mathbb F_p(y)$,
$y=x^q$. This is impossible for $b<q$. Otherwise reduction modulo
$X^q-y$ forces
$$
 \sum_{a=0}^{u_i-1}\frac{y^a}{i+qa}=0,\qquad
 u_i=1+\lfloor (b-i)/q\rfloor,\quad 1\le i<q.
$$
At least $(q-1)/2$ indices share a value $1\le u_i=u\le17$.
Multiplying by the denominators gives a polynomial in $i$ of
degree at most $u-1$, nonzero at zero since its value there is
$\prod_{a=1}^{u-1}qa$. The indices are distinct modulo $p>b\ge q$,
a contradiction.

Consequently $p^{153}=1\bmod q^2$ since $q-1=153\cdot2^{13}$.
The 153 powers of $79956655808$ are distinct even modulo $q$
and exhaust the roots (each is simple modulo $q$).
For $z=17,289$ the odd-order residues are precisely the units
$1\bmod 17$. For each pair of local classes the script forms the
representative $c\in[1,d]$ and the exact order $F$ by CRT and lcm.
It tests the progression starting at $c$ with step $d$ up to
$n/(F+1)$, discarding even numbers, $1$, the two primes dividing
$m$, failures of Fermat's necessary tests and cases $b\le F$.
The remaining checks are stronger than required:
$\gcd(H_b/X,X^d-1)=1\bmod p$, so all orders dividing $d$ are
excluded there. We do not need a primality assumption about
numbers surviving the negative filters.

| $z$ | odd candidates before Fermat tests | gcd tests | largest $b$ tested |
|---|---:|---:|---:|
| 1 | 541 | 48 | 802 |
| 17 | 38 | 3 | 802 |
| 289 | 27 | 1 | 802 |

### Independence above the degree

For each of the eight primes $P$ in the script, $2P\le n<3P$ and
$P\nmid n$. Modulo $P$ the norm is the product over primitive
$d$-th roots of a constant times $(X(1+X/2))^P$. The constant
and the denominator contribute squares since $\varphi(d)$ is
even, and the product of the roots is one. The Legendre bit is
therefore the bit of $\Phi_d(-2)$, and all entries are nonzero
before taking bits. For $d=k\,\mathrm{rad}(d)$ we evaluate
$\Phi_{\mathrm{rad}(d)}((-2)^k)$ by the one- and two-prime
formulas, with invertible denominators checked by modular inversion.

Using columns $(s,s^2,q,sq,s^2q,q^2,sq^2,n)$ from the low bit,
the rows are $93,177,194,92,35,97,164,111$. They have rank eight,
so **every nonempty subproduct** is nonsquare. In particular
each nonempty subproduct of the top three has a prime of odd
valuation above $n$ by the preceding exhaustion and positivity
of the norms. The eight primes used to compute the bits detect the
square classes, and do not themselves divide these norms.

[Reproduce the test](../../Yamamura/Research/check_mixed_conductors.py)
with CPython 3.12.16:

~~~sh
python3 Yamamura/Research/check_mixed_conductors.py
~~~

This uses integer arithmetic only. Primality certificates exhibit
an element of order $P-1$ and check the prime factors of $P-1$
by trial division. Polynomial products use integer multiplication
with slots wider than the unreduced coefficient bound. Reversed
division checks the high coefficients before each reduction.
This finite example is separate from the asymptotic proof and
is not formalized in Lean.

## 9. A bound without a restriction on the number of primes

There is another way to use §2: take a **single composite square**
as the modulus of the ratio count. Keep the count in §1 and now allow
any odd $m>1$, $1\le C,Y\le m$. Put
$$
 K=\frac{\varphi(m^2)}{\lambda(m^2)},\qquad M=CYK
$$
where $\lambda$ is the exponent of the unit group. Then the count is
$$
 \lesssim M+\min\left(m^{2/3}M^{4/9},\
                        m^{71/104}M^{1/4},\ m^{45/52}\right).          \tag{7}
$$
In particular the exponent at $Y=C=1$ is at most $2/3$ when
$K=m^{o(1)}$. This supplements (1): for two prime factors and *large*
$K$, (1) may give more. The same proof lets $M$ in (7) be replaced by
$\max_d CD\varphi(d)/\lambda(d)$ over the specified conductors.
The normalization by the group exponent is as in
[#1017](https://github.com/porarrirr/yamamura-conjecture/pull/1017).
For $C\ge1$ this bounds the union of primes dividing the corresponding
resultants through the degree and the primes **above** the degree
satisfying the order inequality. The latter condition is a restriction
and is not automatic for large prime divisors.

### 9.1. The constant frequency

Use §4 with any number of primes. The number of classes is still
$m^{o(1)}$: the choices for $d$ and the indices each cost at most
$\tau(n)$ and $\prod_{r\mid m}\tau(r-1)\le A_\epsilon^{\omega(m)}m^\epsilon$
for every $\epsilon>0$ (here and below products indexed by $r$ are
over primes). Constants per prime cost $m^{o(1)}$ by the factorial
lower bound on the product of distinct primes. Put $o_r=g_r b_r$
and $v_r=\varphi(r^{e_r})$. Since $o_r\mid v_r$,
$$
 \frac{G}{t}=\frac{\prod o_r}{\operatorname{lcm} o_r}
 \ \Big|\ \frac{\prod v_r}{\operatorname{lcm} v_r}
 =\frac{\varphi(d)}{\lambda(d)}\ \Big|\ K .
$$
Indeed, at any auxiliary prime increasing one valuation raises the
sum by at least as much as the maximum. Apply this twice, using
$\varphi(r^e)\mid\varphi(r^{2a})$ even at $e=0$.
Thus $G/Z=CDG/t\le M$ for $Z=t/(CD)$. If $Z\le1$, counting full
periods as in §4 suffices. Assume $Z>1$.

### 9.2. Unit frequencies for a product of square moduli

Let $P$ be a squarefree product of the primes with $a_r=1,j_r=2$,
possibly omitting some of them. Write $S$ for the CRT product of the
local groups, $f=|S|=\prod_{r\mid P}g_r\le P$. Take any unit multiplier
in the corresponding sum $T(h)$ modulo $P^2$. For $1\le H\le m^2$
and $V=\max(1,f/H)$ the **first absolute moment on units**, divided
by $H$, is
$$
 \lesssim \min\big(P^{2/3}V^{4/9},\
                   P^{71/104}V^{1/4},\ P^{45/52}\big).                 \tag{8}
$$
The empty product has sum 1. Otherwise write $T_U$ for the value on
a unit coset $U$. By orthogonality, (5)'s fourth moment argument, and
the stronger full-group energy estimate below, respectively,
$$
 \sum_U |T_U|^2\le P^2,\qquad
 \sum_U |T_U|^4\lesssim \min(P^3 f^{1/2},P^{45/13}).
$$
For clarity, [Shkredov, Solodkova and Vyugin, Theorem 24](https://arxiv.org/pdf/1302.3839#page=16)
gives $E_2(\Gamma)\ll r^{32/13}(\log r)^{14/13}$ for the group
in §3. The normalized difference identity there gives
$E_2(S_r)/g_r\le E_2(\Gamma)/(r-1)$ by termwise inclusion.
Multiplication by $r^2$ bounds the local sum of fourth powers on
unit cosets by $\ll r^{45/13}(\log r)^{14/13}$. Factor all the coset
sums by CRT. The products of logarithmic losses are $m^{o(1)}$,
using $(\log r)^c\ll_{\epsilon,c}r^\epsilon$. This already proves the
last entry in (8) by the maximum. For related counts of short ratios
in the full prime-square group see also that paper's proof of Theorem 28.

For the other two entries assume $f^3>P^2$, or the trivial $f$ suffices.
With $\lambda_U$ the number of frequencies in $U$, the proof in §2
works verbatim for $P$ in place of $r$: the gcd, spacing, multiplication
and harmonic sum do not require primality. Thus
$$
 \frac{\sum_U \lambda_U^2}{H^2}
 \lesssim (1+f^{3/4}P^{-1/2})/H+f/P^2
 \ll P^{-1/2}f^{-1/4}V .
$$
Cauchy–Schwarz with the second moment bounds the first absolute mean
by $\lesssim P^{3/4}f^{-1/8}V^{1/2}$. Take its geometric mean with
the trivial $f$ using weights $8/9,1/9$ for the first entry of (8).
Cauchy–Schwarz with the fourth moment instead bounds the mean square.
After taking a square root, the two bounds for the first absolute mean are
$$
 \lesssim P^{5/8}f^{1/16}V^{1/4},\qquad
 \lesssim P^{77/104}f^{-1/16}V^{1/4}.
$$
Their geometric mean gives the middle entry. Floors in a real length
$H\ge1$ change the estimates by at most a constant.

### 9.3. All frequencies

Let $P_0$ be the product of all $r$ with $a_r=1,j_r=2$.
At a prime with $a_r\ge2$ always use the trivial $g_r\le r^{a_r/2}$.
At $a_r=1,j_r=1$ use $\sqrt r$ for $r\nmid h$ and $r$ otherwise.
For $r\mid P_0$ use $\sqrt r$ if $r\parallel h$ and $r$ if $r^2\mid h$.
The remaining primes in $P_0$ give the product $P$ in (8).

Partition $1\le h\le H$ by these divisibility choices. Put
$$
 W=\prod_{\substack{a_r=j_r=1\\r\mid h}} r
      \prod_{r\mid P_0} r^{\min(2,v_r(h))}.
$$
Here $v_r(h)$ denotes valuation. Outside $P$ the total cost is
at most $(m/P_0)^{1/2} W^{1/2}$. Write $h=W h'$, discard restrictions
on $h'$ except $(h',P)=1$, and apply (8) up to $H/W$ with the
multiplier changed by the unit $W$ modulo $P^2$. Empty ranges contribute
zero. Dividing by $H$ instead of $H/W$ leaves $W^{-1/2}$, which
covers the loss from
$\max(1,fW/H)\le W\max(1,G/H)$ since all three exponents of $V$ in
(8) are at most $1/2$. For each exponent $\alpha$ of $P$ we have
$(m/P_0)^{1/2}P^\alpha\le m^\alpha$. There are at most $3^{\omega(m)}$
parts. Finally the normalized interval factor in §4 costs at most
$\min(1,H/Z)$ per block, absorbing the increase from $G/Z$ to $G/H$
when $H<Z$. This proves (7).

### 9.4. Consequence in a dyadic interval

For fixed $k$ and $X/2<m\le X$ with $\omega(m)\le k$, sum the counts
in (7) over odd $m$ with common $1\le C,Y\le X/2$. Writing $A=CY$,
the sum, even weighting primes by $\log p$ instead of counting them,
is bounded by
$$
 X^{1+o(1)}\left(A+\min(X^{2/3}A^{4/9},\
                       X^{71/104}A^{1/4},\ X^{45/52})\right).          \tag{9}
$$
Indeed $t_0=\lambda(m^2)/m$ is integral since
$r^a\mid\varphi(r^{2a})$ for every $r^a\parallel m$. For each $t_0\le X$
there are $X^{o(1)}$ such roots: in increasing prime order, after
a prefix of prime powers of product $u$, the next prime satisfies
$r-1\mid t_0 u$ by stripping the primes $\ge r$ from $t_0m$.
There are at most $\max_{z\le X^2}\tau(z)$ choices and at most
$\log_2 X$ choices for the exponent at each of the boundedly many
steps. This is the fixed-$k$ case of #1017's inverse enumeration.
As $K\le X/t_0$, summing gives $\sum K^\delta\le X^{1+o(1)}$
for $0\le\delta\le1$, proving (9) by summing each bound separately.
The logarithm costs $O(\log X)$ since the candidates are at most $X^3$.

For example $Y=\sqrt X,C=1$ gives $X^{1+21/26+o(1)}$ total over
the interval, including all exceptional roots in this fixed-$k$ set.
Neither this average nor the pointwise estimate provides an odd
valuation on the complementary conductors at a specified root.

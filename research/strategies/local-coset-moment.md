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
The same Gauss sum argument at modulus $s$ prime gives a square mean
root $\ll\min(g,\sqrt s)$ for a subgroup of size $g$, including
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

The finite count of §2 is the Lean part. Sections 1 and 3–6, the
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
$D\le\sqrt m$. These checks concern the auxiliary bounds. They do
not certify additional residual roots.

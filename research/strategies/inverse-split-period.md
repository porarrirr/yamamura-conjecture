# A negative square exponent in the second band

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The [Lean file](../../Yamamura/Research/InverseSplitPeriod.lean) proves
the finite statements of §1. The uniform sieve result is a paper proof
candidate (§§2–6). It does not use GRH.

## 1. Results and the role of the sign

Write $n=m^2$ with $m$ odd, $F_n=1+\sum_{j=1}^n Z^j/j$.
For any prime $p\ge5$ in the second band $2p^e\le n<3p^e$, $e\ge1$,
assume $p\equiv3\bmod8$. Write $v_p=(p-1)/2$ and let $A\ge0$ be an integer.
A sufficient condition for `OddSquare.Detects m p` is

$$
 v_p\mid n+A,\qquad
 \left(\frac{3(-2)^A\big((-2)^A-1\big)}p\right)=-1.             \tag{1}
$$

Indeed $-2$ is a square and $(-2)^{v_p}=1$. Put $u=(-2)^A$.
Then $-2^n u=1$ and $3(2^n+1)u^2=3u(u-1)$.
The sign for $A=1$ is automatic since $18$ has the class of $2$.
For even $A$, $p-1$ cannot divide $n+A$. Using $-2$ and $v_p$
retains these cases, including $A=4$.

For nonnegative weights $w_p$ on finitely many such band primes having
the sign in (1), let $C(d)$ bound the total weight of rows where $d$
is a maximal prime power in $v_p$. Then

$$
 \sum_{p:\ v_p\mid n+A}w_p
 \ \ge\ \sum_p w_p-\sum_{d\nmid n+A} C(d).                       \tag{2}
$$

The last sum runs over a supplied finite set containing all the maximal
powers. A failed divisibility has a missing maximal power by unique
factorization. Charge to one such power, then sum by columns. The
declarations `detects`, `mass` and `towers` verify the test, a bound
on the weight of a set of detectors, and the consequence of strict
positivity. A *single* resulting $p$ proves nonsquareness of the actual
discriminant and the symmetric Galois group in every degree $(mp^j)^2$,
$j\ge0$. There is no coprimality condition on $p,m$.

**Pointwise prime supply.** Put
$P=(\log X)^{1/3}$, $L=\log P$, $Y=\log L$.
There are absolute $\theta\in(0,1/10)$ and $\kappa>0$ such that, for
all sufficiently large $X$, all integers $1\le a\le\sqrt Y$ and each
odd $m\in[X,1.01X]$, take $A=a^2$ and suppose

$$
 E_a(m)=
 \sum_{\substack{Y<q\le P^{1-\theta},\ q\ {\rm prime}\\
                 q\equiv1\bmod4,\ q\nmid m^2+a^2}}\frac1q<\kappa .       \tag{3}
$$

Then there are $\gg P/(L^{5/2}\sqrt{\log Y})$ distinct second-band
primes $P<p\le2P$ satisfying (1). The constants are uniform even when
$a$ varies in this range. Only **primes** occur in (3).
Small primes and all higher powers are dealt with in the supply proof.

[The primitive construction #177](https://github.com/porarrirr/yamamura-conjecture/blob/64ec3ad0bab91e83ba345e1ec8e5e128675a374c/research/strategies/plus-one-primitive-cyclotomic-band.md)
and [#586](https://github.com/porarrirr/yamamura-conjecture/blob/27b22b7badd487e8ecb61183c49465917548afe6/research/strategies/inverse-order-atoms.md)
find inverse-order candidates. Their
[alignment obstruction](https://github.com/porarrirr/yamamura-conjecture/blob/27b22b7badd487e8ecb61183c49465917548afe6/research/failures/inverse-order-band-alignment.md)
rules out an unrestricted inverse test. We choose the primes inside
the band first. In the sieve of
[#944 §6](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md)
and [#948](https://github.com/porarrirr/yamamura-conjecture/blob/71678e60aa57b4772b832335f75da82473d4567e/research/strategies/rational-square-periods.md),
charging every missing prime cannot handle $-a^2$. All primes
$q>Y$ equal to $3\bmod4$ are necessarily missing. Here a
half-dimensional sieve removes this whole class from the periods.

## 2. A common band and the sign progression

Put $J=\log(X^2/(5/2))$ and periodize $\psi(Lt)$ with period one,
where $\psi$ is nonzero, smooth, supported in $(-1/100,1/100)$ and
$0\le\psi\le1$. Call the result $w(t)$ and set
$W(y)=w(J/\log y)$, $\beta=\int_0^1 w\asymp1/L$.
On $(P,2P]$, $W(p)>0$ implies $|J-e\log p|<0.02$ for a positive
integer $e$. This gives the required band for the entire root interval.

Let $U=(-2)^A-1$ and take

$$
 K=216\prod_{\substack{r\ge5\ {\rm prime}\\
       (r\le Y,\ r\equiv1\bmod4)\ \text{or}\ r\mid U}}r .
$$

Since $|U|\le 2^Y+1$, $K\le L^{O(1)}$ by Chebyshev's estimate.
Use $1\le b\le K$ with $b\equiv11\bmod216$ and
$b\ne0,1\bmod r$ for all displayed factors. These choices give
$p\equiv3\bmod8$ and $3\nmid p-1$ on $p=Kj+b$.
We can impose the negative sign of (1) on a constant proportion
of the classes.

* When $A=1$ every class works.
* For odd $A>1$, $v_3(2^A+1)=1+v_3(A)$ is odd since $A$ is a square.
  Also $2^A+1\equiv1\bmod8$, so it is not three times a square.
  Some $r\ge5$ occurs to odd exponent.
* For even $A$, $4\mid A$. The coprime odd factors $2^{A/2}\pm1$
  of $2^A-1$ include $2^{A/2}+1$, a nonsquare coprime to $3$.
  This again gives such an $r$.

Fix every other coordinate. Quadratic reciprocity leaves us one
prescribed nonzero quadratic sign modulo $r$. At least $(r-3)/2$
of the $r-2$ allowed classes realize it. Here $(-2/p)=1$.
This proves the assertion uniformly.

We will show that, for each retained class, the weight of primes
$p=Kj+b$, $N<j\le2N$, $N=\lfloor P/K\rfloor$, for which all prime
factors of $v_p$ equal $1\bmod4$ is at least a constant times

$$
 \frac{\beta N}{L^{3/2}}\frac{K}{\varphi(K)}
 \prod_{\substack{r\mid K,\ r>3\\r\equiv3\bmod4}}
                   (1-1/(r-1))^{-1}.                              \tag{4}
$$

Moving the endpoints back to $(P,2P]$ costs $O(K)$ in total.
Summing (4) over the classes cancels the factors from $r\equiv3\bmod4$.
For the remaining primes the net factor is $1-1/(r-1)$.
By Mertens in progressions the product over the split primes up
to $Y$ is $\asymp1/\sqrt{\log Y}$. Extra factors $r>Y$ dividing
$U$ have reciprocal sum $O(1/\log Y)$ by their product bound.
Consequently we obtain weight

$$
 \gg B_0,\qquad B_0=\frac{\beta P}{L^{3/2}\sqrt{\log Y}}.           \tag{5}
$$

All the factors of these $v_p$ exceed $Y$.

## 3. Which distribution statements are needed for (4)?

We use [Teräväinen, *The Goldbach problem for primes of the form
$x^2+y^2+1$*, definitions 3.1, 6.1–6.3, hypothesis 6.4 and theorem
6.5](https://arxiv.org/pdf/1611.08585#page=21), with linear polynomial
$Kj+b$ and weight $\omega_j=W(Kj+b)$. Here $6^3\mid K$,
$(b,K)=1$, $(b-1,K)=2$, and $b-1=2(4h+1)$ with $3\nmid4h+1$
and $24\mid K$. Thus the polynomial is amenable in that paper.
By (6.2) there, membership of $p-1$ in its set $\mathcal S$ is
exactly the asserted restriction on $v_p$ in our progression.
Evaluating definition 6.1 prime by prime gives the arithmetic factor
in (4) up to an absolute constant. The lower bound is uniform for
$K\ll(\log N)^C$ with fixed $C$.

Take $(\rho_1,\rho_2,\sigma)=(.49,.41,3.01)$ in (6.1) there.
For $b_0=\rho_2\sigma-1$, the left integral with its prefactor is
$\operatorname{arsinh}(\sqrt{b_0})/\sqrt{\rho_2}$, at least
$\sqrt{b_0/\rho_2}(1-b_0/6)>.72$. The other term, before the
$10^{-10}$ allowance, is

$$
 \frac1{\rho_1}\int_0^{\sqrt{1-2/\sigma}}
      \frac{\log(\sigma(1-x^2)-1)}{1-x^2}\,dx < .652 .
$$

Indeed the integrand decreases on this interval by differentiation.
Use 32 left rectangles of width $.58/32$, extending just the last
rectangle past the endpoint. For $y=\sigma(1-x^2)-1$, $z=(y-1)/(y+1)$
at the left endpoints, use $\log y\le 2z+2z^3/(3(1-z^2))$.
The [replay](../../Yamamura/Research/check_inverse_split.py) checks
both strict bounds with rational arithmetic.

The extra input needed here is hypothesis 6.4 for a **nonlinear**
phase. We give the details. Use $e(t)=\exp(2\pi i t)$.
The Fourier coefficients of $w$ are
$L^{-1}\widehat\psi(h/L)$, with bounded absolute sum and tail
$O_C(N^{-C})$ past $|h|=N$ for every fixed $C$.
We need the following two distributions, in each case with aggregate
error $\ll_C N/(\log N)^C$ for arbitrary fixed $C$. In all sums
$j\in(N,2N]$, $d$ is coprime to $K$, and $p,t$ denote primes.

1. For the lower semilinear weights at level $N^{.41}$ and cutoff
   $N^{1/\sigma}$, sum $\omega_j$ over $p=Kj+b\equiv1\bmod d$.
   The main term at $d$ is
   $K/\varphi(Kd)\sum_j\omega_j/\log(Kj)$.
2. For the upper linear weights at level $N^{.49}$ and cutoff $N^{1/5}$,
   sum $g(\ell)\omega_j$ over $Kj+b=1+\ell t\equiv0\bmod d$,
   $\ell\le N^{.9}$, $(\ell,K)=2$, $(\ell,d)=1$.
   The main term at $d$ is
   $K/(\varphi(K/2)\varphi(d))\sum_{\ell,j}
       g(\ell)\omega_j/(\ell\log(Kj/\ell))$
   with the same restrictions on $\ell$. Here $g$ is a convolution
   as in definition 6.2, with one variable in
   $[N^{1/\sigma},N^{1-1/\sigma}]$ and divisor-bounded coefficients.

The first zero mode follows from the
[Bombieri–Vinogradov theorem](https://kskedlaya.org/18.785/bombieri.pdf)
at moduli $Kd$, since $K$ costs only powers of $\log N$.
Here and in the second main term, replacing the prime integral by the
displayed mesh sum costs at most powers of $\log N$ after summation.
For the second, put $u=\ell/2$. Then $ut$ is in one invertible
class modulo $(K/2)d$, determined by $(b-1)/2$ and $-1/2$
modulo $K/2$ and $d$ respectively (the latter fraction is modular).
Both $u$ and $t$ are $\gg N^{.09}$ in this sum. Character orthogonality
and the principal character give the displayed density using the
prime number theorem. Omitting primes dividing $(K/2)d$ in the
principal term costs only $O(N^{.9}(\log N)^{O(1)})$.

For clarity, the averaged nonprincipal error follows from the
multiplicative large sieve. Split $u,t$ dyadically at $H,J'$ with
$HJ'\asymp KN$. Separate the product interval by truncated Perron
at half-integer endpoints, height $N^{10}$, on the large-conductor
part. This costs $O(\log N)$ in coefficient mass and a negligible
error since the products are integral. Write $(K/2)d=rs$ where $r$
is the primitive conductor. At fixed $s$, insert coprimality to $s$
in both coefficients. Sum over $r\asymp R$ and use Cauchy and the
large sieve on the two polynomials separately. Apart from log powers,
including $r/\varphi(r)$ and the second moments of divisor functions,
the bound is

$$
 \frac{\sqrt{(H+R^2)(J'+R^2)HJ'}}{R\varphi(s)} .
$$

This saves arbitrary log powers after summing $1/\varphi(s)$
when $(\log N)^B\le R\ll K N^{.49}$ and $B$ is sufficiently large.
For smaller conductors apply Siegel–Walfisz to $t$ at each $u$
before separating the interval. Primes dividing $s$ cost at most
$O(\log N)$ per $u$ inside the character sum. The conductor sum
now costs only a fixed log power, absorbed by the prime estimate.
This verifies the zero modes uniformly in the permitted $g$.

## 4. Nonzero modes at the two sieve levels

Write $F_c(x)=hJ/\log(x+c)$ for $c=0,1$ and $1\le |h|\le N$.
In the first distribution the exponential is $e(F_0(p))$.
In the second it is $e(F_1(\ell t))$. Set $T=|h|J/L^2$, so
$N^{2.9}<T<N^{4.1}$ for large $N$.

**Derivative estimates.** For $u\asymp U_1$, $v,v'\asymp V$,
$U_1 V\asymp P$, $V\ll\sqrt P$, the $k$-th derivatives in $u$
of $F_c(uv)$ and of $F_c(uv)-F_c(uv')$ for $v\ne v'$ have
absolute sizes respectively

$$
 \asymp_k \frac{T}{U_1^k},\qquad
 \asymp_k \frac{T}{U_1^k}\frac{|v-v'|}{VL}.                       \tag{6}
$$

For $c=0$ use $(-1)^k hJ u^{-k}Q_k(\log(uv))$ with
$Q_1(z)=z^{-2}$, $Q_{k+1}=kQ_k-Q'_k$, so $-Q'_k(z)\asymp_k z^{-3}$.
For $c=1$ replacing $u$ by $u+1/v$ incurs an error
$O_k(T/(P U_1^k))$, absorbed also in the difference.

On a progression of step $l$ with $H=U_1/l\ge N^\eta$ for any
fixed $\eta>0$, (6) gives a bound $O_\eta(H N^{-\nu})$ for the
exponential sum on any subinterval, for some $\nu(\eta)>0$.
Indeed the derivative in the progression index has size $T'/H^k$
where $N^2\le T'\le N^{4.2}$ up to fixed factors. Take a fixed
integer $k>10/\eta$ in
[Heath-Brown's derivative estimate, theorem 1](https://arxiv.org/pdf/1601.04493#page=3),
negating the phase if necessary. On lengths below $H N^{-1/(2k)}$
use the trivial bound. On longer lengths the derivative times the
$k$-th power of the length is $\gg N^{3/2}$, while the derivative
itself is $O(N^{-5})$. All three terms save a power for sufficiently
small epsilon. The same single-phase argument gives, for every
$t\le P^{1-\eta}$ and every class $b'\bmod t$,

$$
 \sum_{\substack{P<y\le2P\\y\equiv b'\bmod t}} W(y)
   =\frac{\beta P}t+O_\eta(P^{1-\nu_\eta}/t).                      \tag{7}
$$

It applies also on the interval $Kj+b$ above. Thus
$\sum_j\omega_j\sim\beta N$ and the nonzero modes of both main
terms are negligible by partial summation and divisor bounds.

**Bilinear estimate.** Consider a dyadic sum with bounded-by-divisors
coefficients on $u,v$ separately and on squarefree moduli $d=rs$.
The product $uv$ is restricted to an interval and to $+1$ or $-1$
modulo $d$ (one fixed choice), as well as a fixed residue modulo $K$.
Assume $r\asymp R$, $s\asymp S$ and for some fixed $\eta>0$

$$
 R\le V N^{-\eta},\qquad R S^2\le U_1 N^{-\eta}.                 \tag{8}
$$

The sum of $e(F_c(uv))$ with these coefficients and restrictions is
$O(P N^{-\nu'})$ for some $\nu'>0$. The coefficients of $rs$
need **no** separation. Each modulus can be assigned one allowed
factorization, setting unused pair coefficients to zero.

Apply Cauchy in $r,u$, at cost $R U_1 N^{o(1)}$ in the squared
bound. Inside the expanded square put $g=(s,s')$. Compatibility
forces $v\equiv v'\bmod rg$, since both are invertible modulo $rg$.
For each pair the admissible $u$ form at most $K$ progressions
with step $Kr[s,s']$, by resolving residues modulo $K$ first.
Their ambient lengths exceed $N^{\eta/2}$ by (8). For $v\ne v'$
there are $O(V^2/(Rg))$ pairs, with no additive diagonal term.
Equation (6) therefore bounds this part of the expanded sum by

$$
 \ll N^{-\nu+o(1)} R S^2\frac{V^2}{Rg}
                        \frac{U_1g}{RS^2}
 =N^{-\nu+o(1)}U_1V^2/R,
$$

where $g$ cancels for each $s,s'$ before summing. The diagonal
is $\ll N^{o(1)} U_1 V$ since
$\sum_{s,s'\asymp S}(s,s')\ll S^2\log(2S)$. Multiplication by
the Cauchy cost proves the estimate, using $R/V\le N^{-\eta}$.
Only polylogarithmically many dyadic boxes are needed.

**Checking (8) for both weights.** Write $Z=VN^{-.001}$.
Constant factors in dyadic bounds are absorbed by taking, for example,
$\eta=.0003$ in (8).

* In distribution 1 pass to the von Mangoldt sum by partial summation.
  Proper prime powers cost $P^{1/2+o(1)}$ even after summing the
  moduli, by the divisor bound on $p^j-1$. Use Heath-Brown's identity
  with three short Möbius variables. Explicitly, with
  $M=\mu\,1_{[1,(3P)^{1/3}]}$ one has on this range
  $\Lambda=\sum_{j=1}^3(-1)^{j-1}\binom3j M^{*j}*1^{*(j-1)}*\log$,
  with Dirichlet convolution. Expand
  $(\mathbf1_{\{1\}}-M*1)^{*3}*\Lambda$, which vanishes up to $3P$.
  After dyadic splitting, a variable of length at least $P^{2/3}$
  is unweighted or logarithmic and gives a single sum on a progression
  with power saving by (6), since $d\le N^{.41}$. Summing these bounds
  uses $\sum_{d\le N^{.41}}1/d\ll\log N$.
  Otherwise group into two products, both $\gg P^{1/3}$. Use a single
  variable of size between $P^{1/3}$ and $P^{2/3}$ if available, or
  multiply smaller ones until crossing $P^{1/3}$.
  Thus $P^{1/3}\ll V\ll P^{1/2}$.

  Put $D=N^{.41}$. For $d=q_1\cdots q_j$ in the lower semilinear
  support, $q_1>\cdots>q_j$, $q_1\le N^{1/\sigma}<Z$ and
  $q_1q_2^2\le D$ if $j\ge2$. Take the longest initial product
  $r\le Z$. If $r=d$, (8) holds immediately. If the second factor
  would cross $Z$, then $r>Z^2/D$, so $rs^2\le D^3/Z^2$.
  Its ratio to $U_1$ is $\ll N^{1.232}/(PV)$.
  At any later crossing, $r>Z^{2/3}$ since the next prime is at
  most $\sqrt r$. Now $rs^2/U_1\ll N^{.821}V^{1/3}/P$.
  Both ratios save a fixed power.

* In distribution 2 separate the cutoff $\ell\le N^{.9}$ by Perron
  as above before combining variables. In $\ell=k m'$ group $k$
  against $m't$ with $t$ prime. The total product remains in the
  original interval, the two coefficient sequences are divisor-bounded,
  and $V\gg N^{1/\sigma}$. The condition $(\ell,d)=1$ follows from
  $\ell t\equiv-1\bmod d$. Keep $t\gg N^{.1}$, valid on the original
  range. Then $(t,K)=1$ and $(\ell,K)=2$ follows from the congruence
  modulo $K$. Thus no coefficient coupling remains.

  Put $D=N^{.49}$. In the upper linear support, for each odd $i$,
  $q_1\cdots q_{i-1}q_i^3\le D$. Consequently
  $q_1\cdots q_{i-1}q_i^2\le D$ for **every** $i$, using the
  preceding odd inequality at even indices. Select factors for $r$
  greedily from smallest to largest while keeping $r\le Z$. At the
  first rejection $q_i$, the product already selected is
  $>Z/q_i\ge Zd/D$, because $q_i^2 q_1\cdots q_{i-1}\le D$ and
  $d=(q_1\cdots q_i)r$ at this step. Keep this $r$ and put the rest
  into $s$. Thus $rs^2\le D^2/Z$, giving (8). If there is no
  rejection, $s=1$ and (8) still holds.

These estimates save a power of $N$ uniformly for nonzero modes.
They establish hypothesis 6.4 with room for the log losses.
Theorem 6.5 now gives (4). This argument uses the two sieve supports
separately. A general distribution bound for all moduli through
$N^{.49}$ with this phase has not been assumed.

## 5. Charging prime powers

We record how the common-band weight survives removing large factors
and then missing ones. Use the elementary upper-bound sieve on
integers in one progression, with at most two forbidden classes at
each odd sieving prime. For a starting modulus $t\le 2P^{1-\tau}$,
sieve at primes not dividing $t$ up to $P^\xi$, with $\xi>0$
sufficiently small in terms of fixed $\tau>0$. The upper bound for
the weight is a constant times

$$
 \frac{\beta P}{t}\prod_{\ell\le P^\xi,\ \ell\nmid t,\ \ell>2}
                          (1-\nu(\ell)/\ell),                      \tag{9}
$$

where $\nu(\ell)$ counts the forbidden classes. Here is one derivation.
Group the primes in successive intervals $(z^{2^{-i-1}},z^{2^{-i}}]$
for $z=P^\xi$. In group $i$ truncate inclusion-exclusion at even
order $2(c+i)$ for a fixed positive integer $c$. The upper factors
are nonnegative. Under independent local densities the excess in
each group is at most $C^{2(c+i)}/(2(c+i))!$ since its sum of
densities is bounded. Each group survival product is bounded below
absolutely, so the product of upper factors has the stated bound.
Every sieve divisor is at most $P^{\xi\sum_i 2(c+i)2^{-i}}$.
Choose this exponent below $\tau/3$. Equation (7) applies on combining
the original and sieving classes. Its power saving absorbs
$\sum_{d\le P}\mu^2(d)2^{\omega(d)}/d\ll L^2$ and the reciprocal
of the local product. This proves (9).

First remove rows for which some $q^j\mid v_p$ with $j\ge2$ and
$q^j>P^{1-\theta}$. Their number is negligible, even on integers.
Indeed $q\le\sqrt P$ and for each $q$ there are at most
$O(P^\theta)$ multiples of its first such power. For a prime
$q>P^{1-\theta}$ dividing $v_p$, write $v_p=rq$, $r<P^\theta$.
Here $r$ has only prime factors above $Y$ equal to $1\bmod4$.
In the class $p\equiv1\bmod 2r$, sieve primality of $p$ and
$(p-1)/(2r)$ using (9), excluding $0,1$ outside $2r$. We may fix
$\tau=1/2$ and $\xi$ independently of $\theta$. The cost summed
over $r$ is

$$
 \ll \frac{\beta P}{L^2}
 \sum_{r<P^\theta}\frac1r\prod_{\ell\mid r}(1-2/\ell)^{-1}
 \ll \frac{\beta P}{L^2}
           \sqrt{\frac{\theta L}{\log Y}}=\sqrt\theta\,O(B_0).
$$

In this sum $r$ has the indicated support. Its Euler product has
local terms $1+1/\ell+O(1/\ell^2)$, giving the estimate by Mertens.
Choose $\theta$ small enough to retain a fixed fraction of (5).

For any $d=q^j\le P^{1-\theta}$ with $q>Y$ equal to $1\bmod4$,
estimate rows with $d\mid v_p$ by (9) in the class $1\bmod 2d$.
Forbid $0$ at every sieving prime, and $1$ at primes $3\bmod4$
and at all odd primes up to $Y$, skipping divisors of $2d$.
This is necessary by primality and the conditions on $v_p$.
Mertens again gives

$$
 \ll_\theta \frac{\beta P}{d L^{3/2}\sqrt{\log Y}}
       =O_\theta(B_0/d).
$$

All higher powers together therefore cost $O_\theta(B_0/Y)$,
since $\sum_{q>Y}\sum_{j\ge2}q^{-j}\ll 1/Y$.
Missing first powers cost $O_\theta(B_0 E_a(m))$. Fix $\kappa$
small enough after $\theta$. Applying (2) leaves $\gg B_0$ weight.
Since $W\le1$ this proves the claimed prime count.

## 6. Nonvacuity, finite checks and what remains

For every $q$ in (3) before the divisibility test one can choose
either square root of $-1$ and multiply by $a$ to prescribe $m$
modulo $q$. These classes are nonzero for large $X$. The log of the
product modulus is $O(P)=o(\sqrt{\log X})$. CRT gives odd composite
examples in every sufficiently large interval by requiring
$m\equiv3\bmod6$. For primes, use the Landau–Page argument and
[Maynard (6.15)](https://arxiv.org/pdf/1405.2593#page=10) at the
two endpoints. Omit one prime from the product per possible exceptional
conductor dividing it. This costs at most $2/Y$ in (3). By summing
(6.15) over the nontrivial conductors dividing the remaining modulus
$M$, the character error is
$\ll X\exp(-c\sqrt{\log X})$ after reducing $c$, since $M=\exp(O(P))$.
The principal term is asymptotic to $.01X/\varphi(M)$ for the
von Mangoldt sum. Removing proper powers and primes dividing $M$
leaves primes in the prescribed class. Taking
$X=\sqrt{(8/5)2^k}$ puts the entire root interval strictly in the
third quarter.

For these CRT examples a *fixed* rational square $B/C$ cannot
satisfy a small missing-prime bound on the same split primes:
$C m^2-B\equiv-(C a^2+B)\bmod q$. In any fixed middle window
$(P^\epsilon,P^{1-\epsilon}]$ with $\epsilon>\theta$ the split
primes alone therefore cost
$\frac12\log((1-\epsilon)/\epsilon)+o(1)$ for that positive profile.
The same argument separates distinct negative squares in our range.
The proof gives a new sufficient condition for prescribed roots.
It provides no implication forcing (3) at an arbitrary residual root.
For instance CRT can instead set $m\equiv0\bmod q$ at every prime in
that sum, defeating all choices of $a$ simultaneously.

**Reproduction.** With Python 3.12.16 run
`python3 Yamamura/Research/check_inverse_split.py`.
In addition to the rational bounds in §3 it checks the following.

* The Lean example $m=14947057$, $p=3251$, $e=4$ has prime root
  in the third quarter, $v_p=5^3\cdot13$. Eight heights were evaluated.
  At $m=14947067$ in the same band and quarter,
  $65\mid m^2+1$ but $25\nmid m^2+1$. The actual test value is
  $3024\bmod3251$, a square. Replacing maximal powers with the
  [radical alone fails even at a single row](../failures/inverse-radical-substitution.md).
* At $X=319\cdot2^{8192}$, take primes $p\equiv11\bmod24$ below
  $500000$ with $v_p$ supported on primes $1\bmod4$. A logarithm
  proposes the exponent and exact endpoint inequalities certify
  87 common-band rows. For $a=1,\ldots,10$, keep the negative signs
  with $(v_p,a)=1$. Construct two odd composite roots per $a$ by
  CRT, first supplying all powers and then dropping one prime.
  Of 906 tests, 802 pass the divisibility check, each verified
  directly by modular exponentiation. The other 104 are charged.
  With weight $1+(p\bmod7)$ the loss equals the charge in all
  20 cases. The finite experiment tests the transfer and accounting.
  It does not measure the asymptotic constants.

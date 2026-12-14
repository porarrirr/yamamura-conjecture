# A uniform signed-depth distance and a two-row determinant bound

[Issue #870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
graph node `odd-prime-witness` (exploration, not a proof of this node).
This combines the two local tests and faithful independence of
[#885](https://github.com/porarrirr/yamamura-conjecture/pull/885) with
the height method of [#897](https://github.com/porarrirr/yamamura-conjecture/pull/897).
The new assertions are a uniform lower bound over **all nonzero integral
faithful combinations**, a stronger zero-multiplier case, and a lower
bound after deleting an arbitrary projective row class. They measure
exact depths, not parity. In particular they do **not** delete all
lower-only primes. The arithmetic argument is on paper; the exact Lean
coverage is listed below.

## 1. The bound

Let $q\ge5$ be prime, $n=q^2$, $N=q-1$, $L=\operatorname{lcm}(1,\ldots,n)$,
$A=L F_n$ with the specified constant term 1 in $F_n$.
Take $y=\zeta_{q^2}$, $x=y^q$, $K=\mathbf Q(y)$ and $E=\mathbf Q(x)$.
Put $a=A(x)$ and $b=N_{K/E}A(y)$. Let $G=\operatorname{Gal}(E/\mathbf Q)$
with $\sigma_u(x)=x^u$; write $J=\sigma_{-1}$. For each prime $\ell\mid N$
choose $u_\ell$ of order $\ell$ modulo $q$. Set
$$
\Delta=\prod_{\ell\mid N,\ \ell\ {\rm prime}}(1-\sigma_{u_\ell}),\quad
B=2^{\omega(N)-1},\qquad M=\prod_{n/2<p<n,\ p\ {\rm prime}}p .
$$
Use multiplicative group-ring actions on elements. For each rational prime
$p\equiv1\bmod q$, choose a prime $P_p$ above it in $E$ and write
$$
  A_p=\sum_{s\in G} v_{sP_p}(a)s,\qquad
  B_p=\sum_{s\in G} v_{sP_p}(b)s\quad\text{in }\mathbf Z[G].
$$
Thus the row of $a^U b^V$ is the convolution $R_p=A_pU+B_pV$.
For $U=\sum m_u\sigma_u$ put $\lambda(U)=\sum u m_u\bmod q$.
Writing $g$ for a primitive root mod $q$ and $\xi=\zeta_N$, let
$\widehat U$ denote evaluation $\sigma_g\mapsto \xi$.

For **any** $U,V\in\mathbf Z[G]$ with $(\widehat U,\widehat V)\ne(0,0)$, put
$$
 W=\frac12\sum_{p\equiv1(q)}\|(1-J)R_p\|_1\log p,\qquad
 Z=\frac12\sum_{p\equiv1(q)}\|\Delta R_p\|_1\log p .
$$
Here $\|\cdot\|_1$ is the sum of absolute values of integral coefficients,
and all sums are over rational primes. Unconditionally,
$$
 \boxed{BW\ \ge Z\ \ge
 \begin{cases}
  N\log(M/2)+(2N+1)\log q,&\lambda(U)+\lambda(V)=0,\\[2pt]
  \dfrac N3\big(\log(M/2)+3\log q\big),&\text{otherwise}.
 \end{cases}} \tag{1}
$$
No coefficient-size restriction, GRH or strict-Q3 assumption is used.
By the prime number theorem the respective leading terms are
$(1/2-o(1))q^3$ and $(1/6-o(1))q^3$ for $Z$.

**Two-row determinant.** Choose any $p_0$ with
$(\widehat A_{p_0},\widehat B_{p_0})\ne(0,0)$. In (1) take
$$
 U=B_{p_0},\quad V=-A_{p_0},\qquad
 R_p=A_p B_{p_0}-B_p A_{p_0}.                              \tag{2}
$$
All rows projectively equal to the chosen row over $\mathbf Q(\xi)$
contribute **zero** to $Z$, as do zero faithful rows: $\Delta$ kills
exactly the nonfaithful components. In particular $p_0$ disappears.
The weighted remaining convolution minors obey (1), with the stronger
case when $\lambda(B_{p_0})=\lambda(A_{p_0})$. This compares *two*
different primes without presuming a common orientation. The bound
does not assert a large mass of ordinary unweighted primes: the
convolution coefficients contain depths at $p_0$ as well.

## 2. The two local tests, with the ramification kept

Normalize by $c=L/q^2$, so $a'=a/c$, $b'=b/c^q$. This has no effect
on $\beta=(a^U b^V)^\Delta$ because $\Delta$ kills rational scalars.
Every congruence at $q$ is in the integer ring localized at $q$,
**modulo powers of the rational integer $q$**, not just its maximal
ideal. Define
$$
 T(X)=\sum_{j=1}^{q-1}X^j/j,\qquad
 H(X)=\sum_{1\le j<q^2,\ q\nmid j}X^j/j.
$$
For $z=x,y$, exactly
$$
 q^2 F_n(z)=1+q^2+qT(z^q)+q^2H(z).
$$
Modulo $q$, $H(x)=0$ by grouping each of the $q$ terms with a given
nonzero denominator residue. Also $2T(1)=q\sum_{j=1}^{q-1}1/(j(q-j))$
is zero modulo $q^2$: inversion permutes nonzero residues and their
squares sum to zero modulo $q$ for $q\ge5$. Hence $a'\equiv1+q^2\bmod q^3$.

Write $u=1+qT(x)+q^2$. The conjugates over $E$ are
$u+q^2H(yx^i)$, $0\le i<q$. Products selecting two or more correction
terms vanish modulo $q^3$, while the single correction is
$q^2u^{q-1}\sum_i H(yx^i)=0$ **exactly**, by the geometric series for
each exponent coprime to $q$. Thus
$$
 b'\equiv u^q\equiv1+q^2 T(x)\pmod{q^3}.
$$
Indeed $q(qT+q^2)\equiv q^2T$ and $q\mid\binom q2$ kills the
quadratic term; higher powers contain $q^3$.

Reduction modulo $q$ gives
$\mathcal O_E/q\mathcal O_E=\mathbf F_q[X]/((X-1)^{q-1})$.
The class $T(x)$ is **not zero**: $T(1)=0$ modulo $q$ but
$T'(1)=q-1\ne0$ modulo $q$. It has exact order one in $x-1$ there.
Reindexing gives $\sigma_u T(x)\equiv uT(x)\bmod q$.
For any $r,s$ one has
$(1+q^2(r-s))(1+q^2s)=1+q^2r\bmod q^3$, so the linearization
also holds for negative integral exponents. Consequently
$$
  \beta \equiv 1+q^2\gamma\lambda(V)T(x)\pmod{q^3},\qquad
  \gamma=\prod_{\ell\mid N,\ \ell\ {\rm prime}}(1-u_\ell)\ne0\bmod q.
                                                               \tag{3}
$$
In particular $\beta-1$ is divisible locally by $q^2(1-x)$;
the order in the uniformizer $1-x$ is exactly $2N+1$ if
$\lambda(V)\ne0$. Also $\beta^2-\sigma_2\beta\equiv0\bmod q^3$
by $\sigma_2 T\equiv2T$.

At each $p\mid M$, $A(X)\equiv (L/p)X^p\bmod p$, a unit times a
monomial on the roots. Since $N_{K/E}(y)=x$,
$$
  \beta\equiv x^{p\gamma(\lambda(U)+\lambda(V))}\pmod{p\mathcal O_{E,(p)}}.
                                                               \tag{4}
$$
These primes are all different from $q$. The congruence is meaningful
even for negative exponents because the inputs are units there.

## 3. Nontriviality, including the case of zero first multiplier

For clarity here is the faithful-independence step of #885. At a
nonsplit unramified prime of $E$, its nontrivial cyclic decomposition
group contains a subgroup generated by some $\sigma_{u_\ell}$. Thus
$\Delta$ kills the row of valuations. At $q$ the normalized inputs
are units. Every complex absolute value of $\beta$ is 1, because
$1-J$ is a factor of $\Delta$.

If $\widehat A_p\widehat U+\widehat B_p\widehat V=0$ for all split
rows, then every $\Delta R_p=0$. Indeed all faithful evaluations are
Galois conjugate, and every nonfaithful character kills some subgroup
of prime order. Hence $\beta$ is a global unit, and is a root of unity
by Kronecker. Among $\mu_{2q}$ only 1 is congruent to 1 modulo
$q\mathcal O_E$; (3) forces $\beta=1$. Then (3) gives $\lambda(V)=0$,
and (4) at one first-band prime (Bertrand) gives $\lambda(U)=0$.

If a nonzero faithful dependence existed, divide the coefficients in
$\mathbf Q(\xi)$ by one of smallest valuation at
$\mathfrak q=(q,\xi-g)$ and clear denominators by a common element
outside $\mathfrak q$. This gives integral coefficients with at least
one a unit there. Lift them using $\mathbf Z[G]\to\mathbf Z[\xi]$;
reduction at $\mathfrak q$ is exactly $\lambda$. The preceding
conclusion contradicts the unit coefficient. Thus under the hypothesis
of (1), $\beta$ is not a root of unity, even when both multipliers
vanish modulo $q$.

## 4. Proof of (1)

Let $D$ be the integral denominator ideal of $\beta$. The sum of
the coefficients of every $\Delta R_p$ is zero, so its negative mass
is half the indicated $1$-norm. As no nonsplit valuation remains,
$\log N_{E/\mathbf Q}D=Z$. Each difference after $1-J$ costs at
most a factor two in that norm, proving $Z\le BW$. The ideals
$D,\sigma_2D$ are coprime to $Mq$.

In the first case of (1), $\beta-1\ne0$ and by (3), (4) the integral
ideal $(\beta-1)D$ is contained in $(Mq^2(1-x))$. All conjugates of
$\beta-1$ have absolute value at most 2 and $|N(1-x)|=q$. Therefore
$$
 2^N N_{E/\mathbf Q}D\ge M^N q^{2N+1}.
$$
In the other case put $\delta=\beta^2-\sigma_2\beta$. It is nonzero:
otherwise iterating the equality makes $\beta$ torsion. By (3), (4)
one has $(\delta)D^2\sigma_2D\subseteq (Mq^3)$ and again all absolute
values are bounded by 2. Hence
$$
 2^N (N_{E/\mathbf Q}D)^3\ge (Mq^3)^N .
$$
These are the asserted estimates.

## 5. Scope of the orientation specialization

Taking $U=-1,V=\sigma_t$ gives the signed mismatch for **each** fixed
$t\in G$, with the stronger case at $t=1$. In the notation of #897,
$$
 W=C_t+\frac12\sum_{\substack{p\equiv1(q)\\p\not\equiv1(q^2)}}
       \|(1-J)A_p\|_1\log p .
$$
In fact $B_p=0$ on the latter set by the relative-order argument
of [#811](https://github.com/porarrirr/yamamura-conjecture/pull/811):
a primitive $q^2$-root has relative degree $q$. For $p<n$ the
leading reduction is a polynomial of degree less than $q$ in $y^p$.
For $p>n$, a zero would force
$\sum_{j=0}^{q-1}x^j/(qj+s)=0$ for $s=1,\ldots,q-1$ by expanding
in $1,y,\ldots,y^{q-1}$ over the residue field. Clearing denominators
makes a polynomial in $s$ of degree at most $q-2$ since
$\sum_j x^j=0$, nonzero at zero, a contradiction. Both cases use
$p\ne q$ and $p\equiv1\bmod q$.

The lower-only term cannot simply be dropped. At the strict-Q3
degree $49$ the prime $88\,725\,463\equiv36\bmod49$ has a single
lower contact $x=63\,470\,053$ of depth one and no upper contact.
This is a genuine odd witness, not a failure of the conjecture.
Thus (1) leaves the possible exceptional orientation in **the narrower
split-only statement** of #897 open unless this extra mass can be bounded.

There is a useful cutoff without any prime-distribution hypothesis.
For a fixed orientation and $Y\ge q$, the part of $W$ clipped at
$\lfloor Y/p\rfloor$ per signed coordinate with $p\le Y$ is at most
$$
 \frac{N Y\log Y}{2q}\big(1+\log(Y/q)\big).
$$
Sum $1/p$ over the larger set $1+jq$. Hence $Y=q^{3-\epsilon}$,
$0<\epsilon<2$, gives $o(q^3/B)$ since $B=q^{o(1)}$.
Even for the natural alignment a substantial discrepancy must occur
at higher depths or larger primes. Two even depths can differ and
two odd positions can still cancel. **The unresolved step is to
force odd rational valuation after both layers, not merely a
nonzero signed discrepancy.**

## 6. Verification boundary

[QAdicSignedDistance.lean](../../Yamamura/Research/QAdicSignedDistance.lean)
proves the following general lemmas:

* `harmonic_derivative` and `harmonic_nonzero_mod_cyclotomic`:
  derivative and nonvanishing modulo $\Phi_q$, even after any list
  of additive differences $f(X)-f(X^u)$ with $u\not\equiv1\bmod q$;
* `relative_norm_mod_cube`: the exact $q$-factor product in a
  commutative ring where $q^3=0$ and the correction sum is zero;
* `filter_step`: the linearized multiplicative ratio in that ring.

The arithmetic specialization, support and height inequalities have
not been formalized. No proof-graph claim is made.

Run `python3 Yamamura/Research/check_q_adic_signed_distance.py`
(Python 3.12.16, SymPy 1.14.0). The checker multiplies the actual
$q$ conjugates directly modulo $q^3$ and checks all eigenmultipliers
for every prime $5\le q\le31$. For $q=5,7$ it checks all ten
orientation inequalities by exact integer lattices:
if $\beta=c'/\overline{c'}$ with $c'$ integral, the denominator
ideal has norm $|N(c')|/[\mathcal O_E:(c',\overline{c'})]$, with
index computed by Hermite normal form. The denominator norms are
830 bits for $q=5$ and 6,850 bits for $q=7$. It also verifies the
lower-only examples $p=11$ and $p=88\,725\,463$ respectively by
exact norm divisibility and enumeration of the $q-1$ residue roots.
These finite checks are controls, not a proof at other $q$.

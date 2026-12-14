# A lower-packet parity cut at every prescribed odd composite root

[Scope #871](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7692674890).
Exploration at the node `odd-composite-witness`.
This is a paper corollary of the
[periodic Cauchy bound](periodic-cauchy-fibres.md), with
[#660](https://github.com/porarrirr/yamamura-conjecture/pull/660)'s
cross-prime order issue made explicit. It controls an actual squarefree
kernel under the putative square, not just a mass of integer depths.
It does **not** show that the resulting restriction is impossible.

## Cut at a chosen prime power

Let $m\ge3$ be odd, $n=m^2$, $A=L_n F_n$ with $L_n=\mathrm{lcm}(1,\ldots,n)$,
$R_d=\operatorname{Res}(\Phi_d,A)>0$, and
$W=\prod_{1<d\mid n}R_d$. Choose $q^a\parallel m$, $q$ prime.
Set
$$
 T=q^a,\quad b=m/T,\quad u=n/T=b^2T,\quad
 z=\max\bigl(\{0\}\cup\{v_q(r-1): r\mid b,\ r\text{ prime}\}\bigr).
$$
Assume $z<a$, and put $R=q^{a-z}$. This assumption holds at least
at the largest prime divisor of $m$. Define
$$
 \mathcal B=\{p\text{ prime}:p^{q-1}\not\equiv1\bmod qR\},\qquad
 V=\prod_{1<d\mid n/q}R_d,\qquad U=\prod_{e\mid b^2}R_{T^2e},\qquad W=VU.
$$
In particular $q\in\mathcal B$. The product $V$ uses the original
degree-$n$ coefficients, **not** $F_{n/q}$.
Write
$$
 D=\prod_{\substack{p\in\mathcal B\\v_p(V)\text{ odd}}}p .
$$

For $b>1$ let $C$ be the nonzero integer from §4 of the periodic
Cauchy bound at $t=T$. Then unconditionally
$$
 T\mid v_p(U)\quad(p\in\mathcal B,\ p>n),\qquad
 \prod_{\substack{p\in\mathcal B\\p>n}} p^{v_p(U)/T}\ \mid\ C.       \tag{1}
$$
If $W$ is a square, then
$$
 \boxed{\quad D\mid q\,C\begin{cases}
  1,&2b\le T+1,\\
  L_n,&2b>T+1
 \end{cases}
 \quad\Longrightarrow\quad
 \log D\ll b^4 T\log(2T)=\frac{n^2\log(2T)}{T^3} .\quad}             \tag{2}
$$
For $b=1$ the square assumption instead forces $D=1$ exactly.
In (1) the integer $C$ may be replaced by the gcd of any nonzero
reduced compressed determinant numerators using the same base. The same
divisibility replacement applies in (2), while its size estimate uses
the explicit height certificate.

### Why the whole fibre is forced

Take $p\in\mathcal B\setminus\{q\}$, put $v=v_q(p^{q-1}-1)$, and
fix $d=T^2e,\ e\mid b^2$. Put $e'=e/p^{v_p(e)}$.
We have $1\le v\le a-z$. For each $j\ge1$,
$$
 \operatorname{ord}_{q^j}(p)=\operatorname{ord}_{q}(p)\,
           q^{\max(0,j-v)} .
$$
Indeed the initial order divides $q-1$, and raising the corresponding
unit to an extra $q$-th power increases its $q$-adic distance valuation
from 1 by precisely one, by the binomial theorem. Raising to an exponent
coprime to $q$ does not change that valuation. Meanwhile the $q$-part
of $\operatorname{ord}_{e'}(p)$ divides $q^z$: take the **lcm** of the
orders at the other prime powers, each dividing $r^{j-1}(r-1)$.
Use order 1 for the empty component. Therefore
$$
 \frac{\operatorname{ord}_{T^2e'}(p)}{\operatorname{ord}_{Te'}(p)}
 = q^{(2a-v)-(a-v)}=T,
$$
since $z\le a-v$. This is where a possible other prime $r\equiv1\bmod q$
must not be ignored.

For a primitive $d$-th root the reduction $x$ has order $T^2e'$.
The reduced $y=x^T$ has order $Te'$, and the relative degree just
computed is $T$. Hence the conjugates over the lower residue field
are the **whole** fibre $X^T=y$, consisting of $T$ distinct roots.

For $p>n$ there is no ramification and $e'=e$. The unique lifts of
these roots to roots of unity are permuted by unramified Frobenius, so
all depths in the fibre are equal, not merely simultaneous modulo $p$.
Conversely, if $y$ has order $Te$, every $T$-th root has order
$T^2e$, since $q\nmid e$. Thus the fibres for the different $e$'s
are disjoint and
$$
 v_p(U)/T=\sum_{e\mid b^2}\ \sum_{\operatorname{ord}(y)=Te} E_p(y)
       \ \le\ \sum_{y\in\mu_u} E_p(y).
$$
Here $L_n$ is a unit. The determinant divisibility in §§2–4 of the
periodic Cauchy argument proves (1).

### Low primes and the pure-power endpoint

For $p\le n,\ p\ne q$ in $\mathcal B$, put
$j=\lfloor\log_p n\rfloor$ and $\ell=\lfloor n/p^j\rfloor$.
Then $\ell<\sqrt n=bT$: for $p\le\sqrt n$ use $\ell<p$,
and for $p>\sqrt n$ use $\ell\le n/p$.
A top contact would force the entire reduced fibre above, even if $p\mid b$.
Section 5 of the periodic Cauchy note then gives $\ell\ge(T+1)^2/2$.
This is impossible if **$2b\le T+1$**. In the other case no such
exclusion is used; $L_n$ absorbs every small prime once and
$\log L_n=O(n)=O(b^4T)$, since $b^2\ge T$. The ramified $p=q$
is covered separately by the displayed $q$-factor. In fact the small-prime
cost can always be reduced: any such low-prime contact with $p\ne q$
requires $(T+1)^2/2\le\ell\le n/p^j$, so
$p\le p^j\le 2n/(T+1)^2<2b^2$. In the second case of (2) one can
therefore replace $L_n$ by $L_{\lfloor2n/(T+1)^2\rfloor}$, at log cost
$O(b^2)$.

If $W$ is square, an odd depth in $V$ forces an odd, thus positive,
depth in $U$. At a prime in (1) even the divided depth $v_p(U)/T$
is then positive. This proves the divisibility in (2). Its size estimate
follows from $\log C\ll(u^2/T)\log(2T)$.

If $b=1$, $u=T$ and the determinant from §4 is not needed.
At $p=q$, $A$ is a nonzero monomial modulo $q$; the other small
primes in $\mathcal B$ are excluded as just proved. At $p>n$
a whole top fibre with $y$ of order $T>1$ would force
$$
 \sum_{j=0}^{T-1}\frac{y^j}{s+Tj}=0,\quad s=1,\ldots,T-1.
$$
Its common-denominator numerator as a polynomial in $s$ has degree at
most $T-2$ since $\sum_j y^j=0$, but has $T-1$ distinct roots
and nonzero value $T^{T-1}(T-1)!$ at zero. This is the complete-row
argument of [#811](https://github.com/porarrirr/yamamura-conjecture/pull/811).
So no prime in $\mathcal B$ divides $U$, proving the stated pure-power cut.

## A uniform choice

Take $q$ maximizing $R=q^{a-z}$ among the admissible prime factors.
If $r_*$ is the largest prime dividing $m$, then $R\ge r_*$.
For any other primary factor $q_0^{a_0}$ of $m$, its corresponding
$q_0^{z_0}$ is at most $r_*$: the maximum comes from a single
$r-1$, or is 1. Also $q_0^{a_0-z_0}\le R$, even if $a_0\le z_0$.
This argument applies to the chosen prime as well. Consequently
$$
  q_0^{a_0}\le R^2,\qquad \log m\le 2\pi(R)\log R=O(R)
$$
by the elementary prime-counting upper bound. The allowed lift subgroup
$\{c\in(\mathbf Z/qR)^\times:c^{q-1}=1\}$ occupies exactly $1/R$
of all unit classes, since the group is cyclic of order $(q-1)R$.
In particular this proportion is $O(1/\log m)$.

For normalization, $\log V\sim n^2/q$ uniformly. Indeed for any
nonidentity $n$-th root $x$, the finite geometric sum gives
$$
 F_n(x)=1+\int_0^1 (1-s^n)\frac{x}{1-sx}\,ds,\qquad
 1-\log 2\le \Re F_n(x)\le |F_n(x)|\le 2+\log n .
$$
The real part of the fraction is bounded below by $-1/(1+s)$
(minimize in $\Re x$); compare [#447](https://github.com/porarrirr/yamamura-conjecture/pull/447).
There are $n/q-1$ factors, $n/q\ge m$, and
$\log L_n\sim n$ by the prime number theorem.
Under the square assumption it follows that
$$
 \frac{\log D}{\log V}\ll \frac{q\log(2T)}{T^3}
    \ll \frac{\log\log m}{(\log m)^2}.
$$
This compares a **squarefree** exceptional part to the **full integer**
height of $V$, not to the size of its squarefree part. It does not
estimate the frequency with which actual harmonic primes fall into that
subgroup. In particular $D=1$ remains possible under this argument alone.

## Several cuts at once

For any nonempty set $J$ of primes with admissible primary factors, put
$Q_J=\prod_{q\in J}q$ (the product of their distinct primes),
$V_J=\prod_{1<d\mid n/Q_J}R_d$, and
$\mathcal B_J=\bigcap_{q\in J}\mathcal B_q$ with the bad set of each
individual cut. Under the same square assumption,
$$
 \log\!\prod_{\substack{p\in\mathcal B_J\\v_p(V_J)\text{ odd}}}p
 \ll n^2\sum_{q\in J}\frac{\log(2T_q)}{T_q^3}.
$$
Indeed an odd lower depth requires a contact in a deleted conductor.
That conductor belongs to at least one top packet $U_q$ for $q\in J$.
The individual certificates capture **every positive** bad-prime depth
in its top packet, regardless of cancellation in the overlapping packets.
Taking their product therefore suffices; one need not multiply the
top packets as a factorization of $W/V_J$.

For instance, let $m=qr$ with $5\le q<r<2q$ odd primes.
Then $q\nmid r-1$, so both cross-prime maxima are zero. Here
$V_J=R_qR_rR_{qr}$, of logarithmic size asymptotic to $n^2/(qr)$
by the same integral argument. The bad squarefree part has logarithm
$O(q^5\log q)$, a ratio $O((\log q)/q)$ to the full log size.
The complementary union of the two lift conditions occupies at most
$1/q+1/r$ of the unit classes modulo $q^2r^2$. As with a single cut,
it is not proved that the actual lower support must violate this constraint.

## Checks

Run `python3 Yamamura/Research/check_periodic_cauchy_fibres.py`
(Python 3.12.16, python-flint 0.9.0).
The independent modular-order check uses every odd m from 3 to 601,
every admissible q, every e dividing b², primes ≤127 and the next two primes
above n (set union), retaining primes in the stated nonlift test other than q.
It checks 45,484 order ratios including 1,200 cases p | e,
2,967 cases p > n and 1,227 cases z > 0. The finite check does not replace
the proof. The script also tests three lower-packet witnesses against
the all-prime exclusions of §6 of the companion note:

| n | q | p | root x | divided digit |
|---:|---:|---:|---:|---:|
| 3249 | 19 | 229 | 53 | 220 |
| 56169 | 79 | 1324158817 | 216181932 | 408145211 |
| 106929 | 109 | 9811 | 761 | 3444 |

Here a singleton gcd with $(X^{n/q}-1)/(X-1)$ proves that only the given
residue root can contribute to $V$. The digit is $p^jF_n(x)/p$ modulo $p$
with $p^j$ the greatest power not exceeding n. An ordinary integer lift
suffices because $p^j F_n'$ vanishes modulo $p$ there. Each listed prime
is outside the lift subgroup and prime to n. Since the corresponding
compressed gcd is 1 and the small-prime condition holds, each has
$v_p(U)=0$ and $v_p(W)=1$. The middle example is the witness of
[#711](https://github.com/porarrirr/yamamura-conjecture/pull/711)
rechecked using just the lower packet and the uniform upper cut.
These examples are below the residual cutoff. No excluded residual
root or new Lean theorem is claimed in this supplement.

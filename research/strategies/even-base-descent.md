# Even-base descent and many independent products with large indices

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The descent, primitive prime and product statements in §1 are in
[EvenBaseDescent.lean](../../Yamamura/Research/EvenBaseDescent.lean).
Sections 2–5 are a paper proof candidate. They use no GRH assumption.

## 1. A primitive prime of odd valuation

For every positive even $x$ and odd $d>1$ the integer
$$
                       C=\frac{x^d+1}{x+1}
$$
is nonsquare. In fact if $C=v^2$ and $u=x^{(d-1)/2}$ then $u$ is even and
$$
                     (x+1)v^2-xu^2=1.                       \tag{1}
$$
Take a solution with $u,v\ge0$, $u$ even and minimal. Equation (1)
forces $v\ge1$, $u\ge2$, $v<u$ and $xu<(x+1)v$.
For the last inequality, multiply the opposite inequality by $v$
and use $v<u$ in (1). Put
$$
 u'=(2x+1)u-2(x+1)v,\qquad v'=(2x+1)v-2xu .
$$
Substitution preserves (1), $u'$ is even, and $-u<u'<u$ by the two
strict inequalities. Taking absolute values contradicts minimality.
This gives `quotient`, without a bound relating $x$ to $d$.

Write $B_t=2^t+1$. Let $q$ be an odd prime and
$$
     t=2^a q^{j+1},\qquad a,j\ge0,\qquad q\nmid 2^{2^a}+1.     \tag{2}
$$
Then there is a prime $r\ge5$ with $v_r(B_t)$ odd and
$\operatorname{ord}_r(2)=2t$. Set $u=t/q$, $x=2^u$, $d=q$.
Choose a prime $r$ of odd valuation in $C$. If $r\mid x+1$, then
$C=\sum_{i<q}(-x)^i\equiv q\bmod r$, so $r=q$. But
$x\equiv2^{2^a}\bmod q$ by Frobenius, a contradiction. Thus
$r\nmid x+1$ and its valuation in $B_t$ is unchanged.
The order divides $2t$ and cannot divide $t$. It cannot divide
$2t/q$ either, since $x^2=1\bmod r$ and $x^q=-1\bmod r$ would imply
$x=-1\bmod r$. This proves `primitive`. In particular $r\ge5$
because 2 is impossible and the order at 3 is only 2.

The same $r$ works in
$$
            B_t\prod_{v\in S}B_v,\qquad t\nmid v\quad(v\in S).
$$
Indeed $r\mid B_v$ would imply $2t\mid2v$. The theorem `product`
allows exponents larger than $t$. For any finite set of distinct
positive labels satisfying (2), take the largest member of each
nonempty subset. This gives independence even modulo the classes of
2 and 3. In particular $q$ and $q^2$ both work for every prime $q\ge5$.
These are auxiliary integers. The desired assertion for the actual
conductors $q,q^2$ at degree $q^2$ does not follow without a transfer.

[PR #284](https://github.com/porarrirr/yamamura-conjecture/blob/d4175a01ff6645b632ed27f1263a9b78c63902aa/research/strategies/low-cyclotomic-prime-power-rank.md)
already gave an argument for odd prime powers using binomial series.
[PR #965](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md)
treated the even $3$-smooth labels by a gap between squares.
Here a single descent includes every odd prime base in (2) together with
arbitrary powers of 2 in the label, subject to the displayed exclusion.
For $a=0,q=3,j=0$ the exclusion is essential since $B_3=9$.

## 2. An unconditional construction at large divisor indices

For odd $n$ put $A_n=\operatorname{lcm}(1,\ldots,n)F_n$ and
$$
 R_d(n)=\operatorname{Res}(\Phi_d,A_n),\qquad
 V_s(n)=\prod_{1<d\mid s} R_d(n)\quad(s\mid n).
$$
All columns below use the **same** $A_n$. Write $K=\log X$.
For every sufficiently large real $X$, the following construction gives
$X^{1/2-o(1)}$ odd roots $m$ with $X\le n=m^2\le1.1X$. At each such $n$
there are
$$
         h\gg \frac{(\log X)^{1/5}}{\sqrt{\log\log X}}
$$
distinct divisors $s\mid n$ with $s\ge n^{1-o(1)}$, including $s=n$,
for which the $V_s(n)$ have independent vectors of valuation parities.
Independence persists after deleting the rows at primes up to
$c_0\sqrt{\log X}$ for some absolute $c_0>0$.
The $h$ chosen common-band primes below also give an invertible $h$ by
$h$ matrix of Legendre signs at these columns. They test the products
as units. They need not divide the products.

The full product has a negative test, so these roots lie outside the
residual set. Taking $X=1.55\cdot 2^j$ puts the entire interval strictly
inside a third quarter. This is a construction for composite roots.
It neither places an arbitrary root in this family nor requires a
residual root to exist. The emphasis is on simultaneous independence
at specified large indices including the top one. Compare the
all-but-exceptional estimates of [#961](https://github.com/porarrirr/yamamura-conjecture/pull/961)
and [#963](https://github.com/porarrirr/yamamura-conjecture/pull/963).
The GRH-based construction in #965 addresses a different shape of
factorization and can give independence of **all** the conductors.

## 3. Common-band primes and a one-sided character estimate

Use
$$
 e=\lceil K^{1/5}\rceil,\qquad P=(X/2.4)^{1/e},\qquad
 Y=cK^{1/5}\sqrt{\log K}.
$$
Here $c>0$ is a sufficiently small absolute constant and $\log P\sim K^{4/5}$.
The labels are $25$ and every prime $q\in[Y,2Y]$. Their count is $h$
of order $Y/\log Y$. They are distinct and satisfy (2) for large $X$.
Put $T=\prod_{Y\le q\le 2Y}q$ over primes.
For any nonempty subset $J$ of the labels define
$$
                   B=\prod_{t\in J}3(2^t+1).
$$
It is nonsquare by §1. The associated real quadratic character is
nonprincipal, and $\log(4B)\ll Y^2/\log Y\ll c^2\sqrt{\log P}$
for sufficiently large $X$ depending on $c$.
Choose $c$ so that $4B\le\exp(\tfrac14\sqrt{\log P})$ for every $J$.
In particular $B<P$.

We claim there is a prime $p$ with
$$
 P<p<P(1+.1/e),\qquad (p-1,T)=1,\qquad (B/p)=-1.             \tag{3}
$$
Every prime in this interval satisfies $2p^e\le X$ and $3p^e>1.1X$
since $\exp(0.1)<1.2$.

Here are details of the uniformity and the sign of a possible exceptional
zero. Use a nonnegative smooth nonzero function $f$ compactly supported
in $(0,.1)$ and $f_e(z)=f(e(z-1))$. Let
$W=\sum_p (\log p) f_e(p/P)\sim (P/e)\int f$.
For every nonprincipal character $\chi$ of modulus at most
$\exp(\tfrac14\sqrt{\log P})$,
$$
 \operatorname{Re}\sum_p (\log p)f_e(p/P)\chi(p)
               \le O_f(P\exp(-c_1\sqrt{\log P})).             \tag{4}
$$
We use the smooth prime number theorem of
[Ian Petrow, Introduction to Analytic Number Theory, Proposition 11.1 and (11.4)–(11.7)](https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf#page=81).
The possible real-zero term is $-P^\beta\widehat f_e(\beta)\le0$
for the Mellin transform $\widehat f_e$, so no ineffective lower bound on
$1-\beta$ is needed. To allow the moving weight, in that proof three
integrations by parts give
$|\widehat f_e(\sigma+it)|\ll_f (1+e)^3(1+|t|)^{-3}$ for $0\le\sigma\le1$.
Below height $\exp(\sqrt{\log P})$ the zero-free region away from the
exceptional zero supplies the exponential saving, with the unit-interval
zero count $O(\log(2Q(2+|t|)))$ for conductor $Q$. Above that height the
integrable tail supplies the saving. The gamma integral on the line
$1/2$ costs $O_f((1+e)^3\sqrt P\log(2Q))$. All polynomial losses in
$e\ll(\log P)^{1/4}$ and $\log P$ are absorbed by decreasing $c_1$.
Prime powers cost $O_f(\sqrt P\log^2 P)$ and passing to the inducing
primitive character costs at most $O_f(\log(4B))$ for the quadratic test,
or $O_f(\log q)$ for modulus $q$. The identical zeta argument with the
pole gives the stated asymptotic for $W$.

Consequently at least $(1/2-o(1))W$ has $(B/p)=-1$. For a prime $q\mid T$,
orthogonality in the class $1\bmod q$ and (4) bound its weight above by
$W/(q-1)+O_f(P\exp(-c_1\sqrt{\log P}))$. The coefficients of all
characters in this class are positive. Summing over $q\mid T$ costs
$o(W)$ since $\sum_{q\mid T}1/(q-1)\ll1/\log Y$. This proves (3).
There is no requirement to prescribe many independent symbols at one
prime.

## 4. One common multiplier for all the indices

Form a row over $\mathbb F_2$ for each eligible $p$ using the signs of
$3B_t$ for all labels $t$, with a negative sign encoded as 1.
By (3) no nonzero column combination vanishes on every row. Choose $h$
independent rows. Put $M=\operatorname{lcm}_p(p-1)$ over just these rows.
Then $M$ is even, $(M,T)=1$ and
$$
               \log M\le h\log(2P)\ll K/\sqrt{\log K}=o(K).
$$
Choose $D=Tz$ with $1\le z\le M$ and $D\equiv5\pmod M$. Thus $D$ is odd
and $\log D\le\log M+O(Y)=o(K)$. Take
$$
 m=Dw,\qquad w\equiv1\pmod M,\qquad X\le D^2w^2\le1.1X.
$$
The count is $((\sqrt{1.1}-1)\sqrt X)/(DM)+O(1)=X^{1/2-o(1)}$.
The common factor $w^2$ makes every selected length large at once:
$$
                  s_0=n,\qquad s_q=qw^2\quad(q\mid T).
$$
Each $s_q$ divides $n$ and is at least $n/D^2=n^{1-o(1)}$.
They are distinct and smaller than $n$ since $D$ is a multiple of $T$.
They have residues $25,q$ respectively modulo $M$.

For any selected row, $A_n\equiv c_p(Z+Z^2/2)^{p^e}\bmod p$,
$c_p=\operatorname{lcm}(1,\ldots,n)/p^e$ a unit. Evaluate the resultant
against $1+Z+\cdots+Z^{s-1}$, which is monic of even degree. The values on
$Z$ and $Z+2$ are $1$ and $(2^s+1)/3$ respectively, including when
$p\mid s$. Frobenius and the even degree give
$$
               (V_s(n)/p)=(3(2^s+1)/p)=(3B_t/p)
$$
where $t$ is its label. Thus the selected matrix is invertible. Each
nonempty subproduct is a nonsquare. At the top this is exactly the
[second-band criterion](../../Yamamura/Research/OddSquareCriterion.lean).

## 5. Deletion and limitations

For $.6X<p<.9X$, reduction of $A_n$ is a unit times $Z^p$.
Every $V_s$ is then a square unit. All are positive by conjugate
pairing and nonvanishing. The squarefree part $A$ of each nonempty
subproduct is greater than 1 and has symbol $+1$ throughout this
first band. Applying (4) with a fixed bump inside $(.6,.9)$ at scale
$X$ contradicts $4A\le\exp(\tfrac14\sqrt{\log X})$. The prime number
theorem for the primorial now implies that deletion of every prime
up to $c_0\sqrt{\log X}$ leaves each subproduct with an odd valuation
for small absolute $c_0>0$.

This argument constructs $m$ **after** choosing the rows. At a prescribed
residual $m$ there is no reason for those congruences to hold. Even the
integer $B_{q^2}$ having a primitive odd valuation does not assert that
this prime has the same valuation in $V_{q^2}(q^2)$.

## 6. Reproducible check

Run the following with Lean 4.36.0, the pinned Mathlib and Python 3.12.16.

~~~sh
lake build Yamamura.Research.EvenBaseDescent
lake env leanchecker --verbose Yamamura.Research.EvenBaseDescent
python3 Yamamura/Research/check_even_base_descent.py
python3 scripts/verify.py --report .lake/descent.json
~~~

The Lean module imports natural factorization, modular arithmetic, geometric
sums, products and finite fields, together with arithmetic tactics. Its local
build took 146.86 seconds with a peak child RSS of 915,204 KiB. The separate
kernel replay took 289.62 seconds and 1,410,836 KiB on the same shared host.

The [finite example](../../Yamamura/Research/check_even_base_descent.py)
uses a fixed list of 95 prime labels starting at 457 and ending at 1091,
with $457^2$ at the top in place of 25. Its chosen common modulus is twice
the lcm of the odd numbers through 449. The scan tests $p\equiv23\pmod{24}$
in $[50015,6000000)$ with $p-1$ dividing the modulus. Logs only propose
pairs. Each retained pair passes exact primality and integer band checks.
At a constructed 131,073-bit odd square degree in the strict third quarter,
the shortest length has 127,978 bits. The 126 rows have rank 96 on all
96 specified columns. There are 70 negative signs at the top. This checks
one finite construction, independently of the asymptotic estimates.

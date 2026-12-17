# Separating signed divisor lengths at an arbitrary fixed modulus

[Prime roots #870](https://github.com/porarrirr/yamamura-conjecture/issues/870) ·
[Composite roots #871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The [Lean module](../../Yamamura/Research/MixedResidueSupport.lean)
proves the order and projection assertions in §2. The remaining
argument is a mathematical proof candidate. The distribution input is
the fixed-field paper argument of [#949, §§3–4](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md).
It uses no GRH. We do not assume a uniform version for varying fields.

## 1. A single degree and all of its conductors

Fix **any** integer $B>1$, $a\ge1$ and $0<\epsilon\le1$. For $X$
sufficiently large take $(\log X)^\epsilon\le P\le\log X$ and put
$L=\log P$. There are $\theta\in(0,1/10)$ and $\kappa>0$ depending
only on $B,a,\epsilon$. Let
$$
 \mathcal Q=\{q\text{ prime}:P^\theta<q\le P^{1-\theta}\},\qquad
 E\subseteq \mathcal Q,\qquad \sum_{q\in E}1/q<\kappa,\qquad
 U=2\prod_{q\in\mathcal Q\setminus E}q .
$$

For any odd $n\in[X^2,1.01^2X^2]$ use the **same** cleared polynomial
$A_n=\operatorname{lcm}(1,\ldots,n)F_n$ and write
$$
 R_d=\operatorname{Res}(\Phi_d,A_n),\qquad
 V_l=\prod_{d\mid l,\ d>1}R_d\quad (l\mid n).
$$
Take any list of lengths $l\mid n$ with choices $\eta_l=\pm1$ such that
$$
 U\mid\eta_l l-1,\qquad 2^a\mid\eta_l l-1,\qquad
 j_l=(\eta_l l-1)/2^a\bmod B.                                    \tag{1}
$$
The signs may depend on the length but stay fixed across the auxiliary
primes. The choice $a=1$ always meets the binary condition.

**Claim.** Every rational square relation among these $V_l$ uses
each nonzero label $j_l$ an even number of times. For each nonempty
set of labels of odd multiplicity there are $\gg_{B,a,\epsilon}P/L^3$
primes $P<p\le2P$ where all terms are units and their product has
negative sign. In particular, if every $l>1$ dividing $n$ meets
(1) with distinct nonzero labels, all $\tau(n)-1$ individual $R_d$
are independent modulo rational squares. Indeed the change of basis
from the $R_d$ to the $V_l$ is triangular with diagonal one.

At $n=m^2$ this gives the nonsquare discriminant as soon as $l=n$
has a nonzero label, by the
[full conductor identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
Each of its negative tests gives the symmetric group also at
$(mp^i)^2$, $i\ge0$, by the
[band criterion](../../Yamamura/Research/OddSquareCriterion.lean).
The assertion about relations also holds across degrees in the interval,
with a common $U$ and $a$. Taking $l=n$, $\eta_l=1$, $a=3$ gives
the label $(m^2-1)/8\bmod B$ for odd squares.

For example, for a prime root $m=r$ take $r\equiv\pm1\bmod U$,
with $\eta_r$ chosen accordingly and $\eta_{r^2}=1$. At $a=1$
the two layers are independent if $\eta_r r$ and $r^2$ are distinct
modulo $2B$ and neither is 1 modulo $2B$. This can distinguish two
layers even when all common auxiliary primes divide $r^2-1$.

The fixed odd and pure binary ranks of #949 leave a difficulty at
a mixed modulus. If $6\mid B$ and one uses only the full phase,
then $p\equiv1\bmod12$. The order-two value $-3$ is a square and
the two order-three values have product 27, also a square. This
forces two independent relations in that table. Merely combining
the individual prime-power ranks can also miss a tuple of labels
of even multiplicity in every separate coordinate. We use the
**unitary divisors** $d\mid B$, meaning $\gcd(d,B/d)=1$,
including $B$ itself. A single one of these divisors suffices for
each proposed relation. The divisor can change with the relation.

## 2. A projection preserving a private odd valuation

Let $S$ be a nonempty subset of the abstract labels $1,\ldots,B-1$.
Choose $j_0\in S$ maximizing its additive order $s=B/\gcd(B,j_0)$.
Write
$$
 d=\prod_{\ell\mid s,\ \ell\ {\rm prime}}\ell^{v_\ell(B)},\qquad c=B/d.
$$
Then $s>1$, $(d,c)=(s,c)=1$ and $c\mid j_0$. The order of $j_0$
modulo $d$ is still $s$. A label agreeing with it modulo $d$ has
order divisible by $s$, hence exactly $s$ by maximality. It too
is zero modulo $c$ and so equals $j_0$. This is the Lean theorem
`project`, using `period_iff` and `split_support`.

For $s>3$ there is a prime $\rho\ge5$ with
$$
 \operatorname{ord}_\rho(-2)=s,\qquad v_\rho(\Phi_s(-2))\text{ odd}.
$$
Indeed apply [Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2)
for the base 2, also the [Lean result of #994](https://github.com/porarrirr/yamamura-conjecture/blob/77dd713056f32c97174e101da8684b023f7ccc42/Yamamura/Research/CharacteristicRepunit.lean),
at the index
$$
 k=2s\ (s\text{ odd}),\qquad k=s\ (4\mid s),\qquad
 k=s/2\ (s\equiv2\bmod4).
$$
In all cases $k>2$, $k\ne6$. The prime has order $k$ for 2, so
the order for $-2$ is $s$. For odd $s$ the whole valuation in
$2^{2s}-1$ is in $2^s+1$. For $s=2k$ with $k$ odd the other factor
$2^k+1$ is a unit. For $4\mid s$ no change is needed. In each case
the smaller cyclotomic factors of $(-2)^s-1$ are units by order.

Crucially $\rho\nmid d$ since $s\mid\rho-1$ and every prime of
$d$ divides $s$. It is allowed that $\rho$ divides the **original**
$B$. Let $z$ be a primitive $d$-th root of unity, and consider
$$
                      u=\prod_{j\in S}3(1+2z^j).                 \tag{2}
$$
In a cyclotomic field of conductor supported on $2d$ containing $z$,
the prime $\rho$ is unramified. Reduction is injective on $\mu_d$.
At a prime above $\rho$, exactly one primitive $s$-th root reduces
to $-1/2$. The product of $1+2w$ over primitive $s$-th roots $w$
is $\Phi_s(-2)$, so the corresponding valuation is odd. Conjugate
the prime to give this valuation at $w=z^{j_0}$. Only $j_0$ in $S$
has this image, and $u$ has odd valuation there. Projecting first
is what prevents ramification or duplication from losing this witness.

## 3. A compatible Frobenius class for one product

For odd $d$ put $b=d$, $h=b$, $g=2$. For even $d$ put $b=2^a d$,
$h=2b$, $g=1$. We use $H=hg=2b$ and primes
$$
 p=1+Hv,\qquad D=gv\equiv1\bmod b,\qquad (2/p)=1 .
$$
Take $K=\mathbb Q(\zeta_h)$, $\zeta=\zeta_b$ using compatible roots,
$z=\zeta^{2^a}$ of order $d$ in (2), and $R=K(2^{1/h})$.
Over $K$, $R$ is cyclic of degree $b$. For odd $b$ use Eisenstein
at 2. For even $b$, $8\mid h$, so $\sqrt2\in K$ and the radical is
a $b$-th root of $\sqrt2$. A proper degree would make $\sqrt2$
an $\ell$-th power in $K$ for some prime $\ell\mid b$, by taking
the power of the radical fixed by the subgroup of multipliers.
For odd $\ell$ this contradicts its valuation at 2, a power of 2.
For $\ell=2$ it would put $\sqrt[4]2$ in an abelian extension
of $\mathbb Q$, impossible since $\mathbb Q(\sqrt[4]2)$ is not normal.

The maximal abelian subfield of $R$ is $K$. Indeed $R/\mathbb Q$
is Galois, and complex conjugation inverts its cyclic subgroup over
$K$. An abelian quotient kills the squares of that subgroup.
For even $b$ the remaining possible quadratic field over $K$ is
$K(\sqrt[4]2)$, excluded as above. Thus on $R$ one can prescribe
$2^{1/h}\mapsto\zeta\,2^{1/h}$ over $K$ together with any rational
cyclotomic automorphism fixing $K$.

Impose $p\equiv1+h\bmod hb$, and for odd $b$ impose also
$p\equiv7\bmod8$. This gives the displayed conditions, with $v$
odd and coprime to $b$. For every prime outside $2b$ dividing
$3(2^d-(-1)^d)$ impose any nonzero residue other than 1, postponing
$\rho$ when $s>3$. These conditions keep every such prime out of $v$.
Use a cyclotomic field $A$ containing $K$ for these progressions
(including the modulus 8), initially omitting $\rho$.

* If $s>3$, $RA$ is unramified at $\rho$. By §2 the quadratic
  extension $RA(\sqrt u)/RA$ has degree two. Extend the chosen
  automorphism of $RA$ to send $\sqrt u$ to $-\sqrt u$. Over $RA$
  adjoining $\zeta_\rho$ has full group $(\mathbb Z/\rho)^\times$
  by total ramification at $\rho$. Its intersection with
  $RA(\sqrt u)$ is at most quadratic over $RA$. Therefore consistency
  can require at most a choice of quadratic sign at $\rho$.
  Both signs admit a nonzero residue different from 1 since
  $\rho\ge5$. Extend to the compositum with that residue.
* If $s=2$, all nonzero labels in $S$ have order two, so just one
  occurs. Here $d$ is a power of two and $u=-3$. Taking
  $p\equiv2\bmod3$ gives the negative sign.
* If $s=3$, $d$ is a power of three. Any order-two label projects
  to zero and contributes the square 9. The two possible order-three
  factors are $\pm3\sqrt{-3}$. If both occur their product 27 has
  negative sign at $p\equiv1\bmod3$, $p\equiv7\bmod8$. If just one
  occurs, complex conjugation changes $u$ by the ratio $-1$,
  nonsquare in $K$ since the conductor is odd. Thus $\sqrt u$
  cannot belong to an abelian extension of $\mathbb Q$ containing
  $K$. Otherwise $K(\sqrt u)/\mathbb Q$ is abelian, so the ratio
  of the conjugate square root to the original is fixed by the
  group over $K$, giving a square root of $-1$ in $K$. As $RA/A$
  has odd degree, $\sqrt u$ is absent there too. Again impose the
  negative sign.

Extend to the normal closure $F$ over $\mathbb Q$ and take the
conjugacy class $C$ of this lift. All possible ramified primes
divide $2b\cdot3(2^d-(-1)^d)$ by the radical discriminants and
the product over all $d$-th roots. Every prime of $H$ ramifies,
and all ramified primes are excluded from $v$. For an unramified
prime of this class, choose a prime above it realizing the given
automorphism. In the residue field $\zeta$ is $2^{(p-1)/h}=2^D$,
so $z$ is the actual $2^{D2^a}$. This fixes the labeling at the
rational prime. The product (2) has negative symbol by Frobenius,
and every factor is a unit after excluding the finite set above.

## 4. From a class to the desired negative test

For clarity, the exact distribution input from
[#949, equations (5)–(9)](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md)
is as follows. For fixed $F,C,H$ as above the moving-band prime estimate
has level $P^\nu$ away from the ramified primes for some $\nu>0$.
The corresponding estimate for integers holds up to $P^{1-\xi}$
for every fixed $\xi>0$. The positive weight puts $p$ in the
second band for every degree in $[X^2,1.01^2X^2]$. The class
requires $p\equiv1\bmod H$, with $H\ge 6$, and rules out all
ramified primes from $v=(p-1)/H$. These are exactly the field-specific
conditions used in the cofactor sieve there.

Indeed one removes $p\equiv1\bmod q$ up to $P^\theta$ at unramified
primes, losing the local fraction $1/(q-1)$. The lower bound is
$\gg_{F,C} P/(\theta L^3)$ for sufficiently small fixed $\theta$.
Removing nonsquarefree $v$ costs $O(P^{1-\theta})$.
Since $v<P$, a prime factor above $P^{1-\theta}$ would force
$v$ itself to be prime. The two linear forms $v,Hv+1$ give an
upper bound $O_H(P/L^3)$ independent of $\theta$. For each $q\in E$
the remaining loss is $O_{H,\theta,\epsilon}(P/(qL^3))$ by sieving
$v/q,Hq(v/q)+1$. Choose $\theta$ small, then $\kappa$ small.
Only finitely many $S$ are involved at fixed $B$, so take uniform
constants. This gives the claimed number of primes with $v$ squarefree
and supported on $\mathcal Q\setminus E$. This invocation of #949
does not assume its simultaneous sign theorem for mixed $B$.

Now $D\mid U$. Using (1), $D\equiv1\bmod b$ and the reduction of
$\zeta$ in §3 gives
$$
              2^{\eta_l l}=2\zeta^{(\eta_l l-1)/D}
                     =2 z^{j_l}\pmod p .
$$
Negative exponents are interpreted in the unit group. Changing the
sign of $l$ multiplies $1+2^l$ by a square since $(2/p)=1$.

For completeness, in the second band $2p^e\le n<3p^e$,
$A_n\equiv c_p(Z+Z^2/2)^{p^e}\bmod p$ with
$c_p=\operatorname{lcm}(1,\ldots,n)/p^e$ a unit. Only the indices
$p^e,2p^e$ survive. Taking the resultant with the monic
$G_l=1+\cdots+Z^{l-1}$ gives, also when $p\mid l$,
$$
 V_l\equiv c_p^{l-1}\big(2^{1-l}(1+2^l)/3\big)^{p^e}\pmod p .
$$
Here the linear resultant at $Z$ is 1 and at $Z+2$ is $G_l(-2)$,
since $l$ is odd. Compare
[#965, §3](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md).
Thus the symbol of $V_l$ is that of $3(1+2z^{j_l})$.
The zero label gives 9. Taking $S$ to be the nonzero labels
of odd multiplicity now proves the claim.

## 5. Finite verification without a prime distribution estimate

Run the following commands from the repository root with CPython 3.12.16
(standard library, assertions enabled) and Lean 4.36.0.

```sh
python3 Yamamura/Research/check_mixed_residue_support.py
lake build Yamamura.Research.MixedResidueSupport
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/mixed.json
```

**An actual eight-conductor example.** Take $B=24$, $a=3$.
The script constructs distinct primes $r,s$ congruent to 17,25
respectively modulo 192, both 1 modulo the least common multiple
of the eight $v$ below. The test for a candidate $t$ checks
$5^{69}\mid t-1$, $t<5^{138}$, $2^{t-1}=1\bmod t$ and
$\gcd(2^{(t-1)/5}-1,t)=1$. The order at each prime dividing $t$
is a multiple of $5^{69}$, proving primality. The 1,253-bit degree
$n=(rs)^2$ lies in $[A,1.01A]$ with $A=3\cdot2^{1251}$.
The divisor lengths $s,s^2,r,rs,rs^2,r^2,r^2s,r^2s^2$ have labels
$3,6,2,5,8,12,15,18$. Neither the projection to 3 nor that to 8
can distinguish them all from one another and from zero.

| $d$ | $v$ | $p$ | $e$ | negative sign bits |
|---:|---:|---:|---:|---:|
| 8 | 149 | 19073 | 88 | 43 |
| 8 | 167 | 21377 | 87 | 99 |
| 3 | 5767 | 34603 | 83 | 28 |
| 24 | 8137 | 3124609 | 58 | 211 |
| 24 | 10547 | 4050049 | 57 | 80 |
| 8 | 14837 | 1899137 | 60 | 236 |
| 24 | 24569 | 9434497 | 54 | 221 |
| 24 | 24637 | 9460609 | 54 | 130 |

The least significant bit corresponds to the first length.
All signs are computed directly with exponent $l$, in addition to
the phase check. The eight rows have binary rank eight, so none
of the 255 nonempty products of the $R_d$ is a rational square.
The top phase by itself would always give a positive sign at label
12. The script proves primality of the small tests by trial division.
In these finite checks all length signs $\eta_l$ are positive.
There is no need for $(2/p)=1$ or $D\equiv1\bmod b$ here. Use
$x=(2^D)^{D^{-1}\bmod b}$ and check $x^D=2^D$, $x^b=1$ directly.

**Abstract rank and actual labels.** Take $a=3$, $A=3\cdot2^{15603}$,
$Q$ the product of the 705 primes in $(72,5500]$. For each
$2\le d\le72$, set $b$ as in §3 and enumerate $p=1+2bv$ for
all 248,160 products $v$ of two distinct primes in $Q$, restricted
by exact integer roots to the common band for $[A,1.01A]$.
Of 347,712 candidates, 34,574 are prime. Discard the 14,264
whose normalized $x$ has order smaller than $b$. The remaining
20,310 rows have no zero entries. For each $2\le B\le72$,
extend the rows at its unitary divisors to the $B-1$ nonzero labels
by periodicity. Binary elimination gives all 2,556 pivots in total.
Using only $d=B$ loses rank at all 12 multiples of 6, and also at
20 and 40. The script checks the forced relations at multiples of 6.
For each attainable nonzero label choose $m\equiv1\bmod Q$ by CRT
and check a negative test by direct powering at $n=m^2$. This gives
1,208 checks, counting labels separately at each modulus.
The numerical tests are outside Lean.

## 6. Limitations

The hypotheses restrict the available divisors of $\eta_l l-1$.
There is no assertion that an arbitrary residual root satisfies them.
For example $\log U\ll P^{1-\theta}=o(\log X)$, so one can choose
$m\in[X,1.01X]$ congruent to 1 modulo $2^a B U$. For $l=m^2$
all the constructed tests at this $B$ and positive sign give 9.
This example shows failure of this supply of tests, leaving open
the signs at other primes. The first pointwise problem is to
obtain a witness for the full product without a suitable common
cofactor or when the full length has zero label.

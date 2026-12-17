# Simultaneous separation at one ambient degree

The conditional transfer is formalized in
[DivisorSignTransfer.lean](../../Yamamura/Research/DivisorSignTransfer.lean).
The fixed-modulus application is a paper candidate for
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).

## 1. What can survive a family of tests?

Fix one odd degree $n>1$ throughout. Let
$$
 D(s)=\{d>1:d\mid s\},\quad L=\operatorname{lcm}(1,\ldots,n),
 \quad R_d=\operatorname{Res}(\Phi_d,L F_n),\quad
 C_s=\prod_{d\in D(s)}R_d.
$$
Even for small $s$ the polynomial in $R_d$ is the **same** $L F_n$.
Only $C_n$ equals the full conductor product at the ambient degree.

Call $(p,e)$ admissible if $p\ge5$ is prime, $e\ge1$ and
$2p^e\le n<3p^e$. Write $a_s(p)=3(2^s+1)\bmod p$. A test for
$T\subseteq D(n)$ is an admissible pair with $\prod_{s\in T}a_s(p)$
nonsquare modulo $p$. The other entries in that row can vanish.

* **Proper version.** If tests exist for every nonempty $T$ except
  possibly $\{n\}$, no nonempty proper subproduct of the $R_d$,
  $d\in D(n)$, is a rational square. This includes subproducts
  containing the primitive conductor $n$.
* **Full version.** With the extra test for $\{n\}$ the classes of
  all $R_d$ are independent. At $n=m^2$ with $m\ge3$ odd the
  discriminant is nonsquare and the Galois group is $S_n$.

The two versions are Lean theorems with explicit hypotheses
(`divisor-band-proper`, `divisor-band-independent`,
`divisor-band-symmetric`). In the first version even if all
nonempty proper subproducts are nonsquares, the product of **all**
packets could still be a square. At a residual root the extra
test is impossible by definition. The full version is a stronger
conclusion about individual packets on roots already detected by
the second band. It does not enlarge the set of roots detected
by that band.

### Proof and the location of the exceptional column

For odd $s$, even without $s\mid n$, the second-band congruence is
$$
 C_s\equiv c^{s-1}\frac{2^s+1}{3}\pmod p,\qquad
 c=\frac{L}{2p^e}\not\equiv0\pmod p.                            \tag{1}
$$
Indeed the product of cyclotomic polynomials is the geometric
sum of length $s$. The reduction of $L F_n$ has only the two
terms in degrees $p^e,2p^e$. Use the geometric resultant with
degree bounds $s-1,n$. This generalizes the calculation in
[#945](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/Yamamura/Research/SignedBandProduct.lean)
by separating the two lengths. In Lean the original theorem
remains a specialization of `secondBandIntegral_resultant_mod_length`
(`divisor-band-length`). The resulting identity
$a_s(p)=C_s(3/c^{(s-1)/2})^2$ in the residue field
(`divisor-band-residue`) applies at $p\mid s$ and at zero.

For nonempty $S\subseteq D(n)$ there exist nonempty
$T\subseteq D(n)$ and an integer $z$ such that
$$
 \prod_{s\in T} C_s = z^2 \prod_{d\in S}R_d,\qquad
 T=\{u\}\ \Longrightarrow\ S=D(u).                              \tag{2}
$$
Take the largest conductor still wanted and toggle its divisors
greater than one, descending until none remain. Every repeated
factor enters an integral square. In particular, if there is only
one toggle, the initial subset was its entire divisor set.
The Lean proof `expansion` (`divisor-basis`) works for arbitrary
integers including zero. Multiply (1) over $T$ and use (2). An
integer square over the rationals is an integer square, which then
contradicts the negative symbol. For proper $S$, (2) excludes the
one test $T=\{n\}$ that we dropped.

When a collection of rows has no zeros, encode minus by 1. In
the cumulative basis the proper version follows if their binary
kernel is contained in $\langle e_n\rangle$. Under the change of
basis this exceptional vector becomes the vector of all ones.
The condition is a test on the elementary numbers $a_s(p)$.
There is no need to factor any $R_d$ or find a prime where a
single $R_d$ has odd valuation.

## 2. A signed residue criterion at a prescribed root

This section and §3 are paper arguments (`divisor-fixed-labels`).
They use the fixed-field band estimates and the rank argument of
[#949, §§3–5](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md#5-full-rank-for-every-fixed-odd-modulus).
The signed case below allows different prime factors of the root
to be near $+1$ or $-1$ in the auxiliary progressions. The same
sign for a given factor must work at almost all the primes in the
specified weighted sense.

Fix odd $B>1$ and $0<\epsilon\le1$. For $X$ sufficiently large,
take $X\le m\le1.01X$ odd, $n=m^2$,
$(\log X)^\epsilon\le P\le\log X$. Choose a sign $\eta_r$ for
each distinct prime $r\mid m$, and extend completely
multiplicatively to all divisors $s\mid n$. Define
$$
 E_\eta=\sum_{\substack{P^\theta<q\le P^{1-\theta},\ q\ {\rm prime}\\
             \exists r\mid m,\ r\ {\rm prime}:\ r\not\equiv\eta_r\bmod q}}
             \frac1q,\qquad
 j_s=\eta_s s-1\pmod B,\qquad h_s=\mathbf1_{\eta_s=-1}.
$$

**Claim.** There are $0<\theta<1/10$ and $\kappa>0$ depending only
on $B,\epsilon$ such that if $E_\eta<\kappa$, the binary span of
admissible rows having no zeros on $D(n)$ contains the following
vectors:
$$
 (\mathbf1_{j_s=j})_{s\in D(n)}\quad(0\ne j\bmod B),
 \qquad (h_s)_{s\in D(n)}.                                    \tag{3}
$$
In particular attach to $s$ the column
$(e_{j_s},h_s)\in\mathbb F_2^{B-1}\oplus\mathbb F_2$, with $e_0=0$.
If the columns have no nonzero relation except possibly the
singleton $n$, the proper version applies. If they are independent
the full version applies. In every case a square subproduct
requires (2) with an even count in each nonzero signed label and
an even count of negative signs. There is no bound imposed on the
number of divisors for this necessary condition.

**Proof.** For each $b>1$ dividing $B$ take the lifts in §5.1 of
#949, now specifying $p\equiv7\bmod8$ in place of
$p\equiv3\bmod4$. Enlarge the cyclotomic modulus by a factor 2.
The compatibility with the prescribed action on $2^{1/b}$
is unchanged. Indeed the extension by this radical has odd
degree $b$ over $\mathbb Q(\zeta_b)$, and complex conjugation
inverts its cyclic group. Thus its intersection with the enlarged
abelian field is still $\mathbb Q(\zeta_b)$. Use all lifts to the
compositum with the quadratic phase fields. The invariance proof
of §5.2 only uses that a square root fixed by the ratios of these
lifts lies in the radical–cyclotomic compositum, hence in the
cyclotomic field by odd degree. The orbit calculation of §5.3
uses $p\equiv3\bmod4$ and the unchanged odd progressions. For
clarity, the product over an orbit of order $t>1$ at modulus $b$
has sign $(\Phi_t(-2)/p)$, negative precisely for squarefree $t$.
The orbit elimination over the divisors $b\mid B$ therefore
still gives full rank on nonzero abstract labels.

The common band is selected using $X^2$ and $n$, **never** the
size of a column $s$. The sieve of §§3–4 of #949, with
$H_0=2b$, supplies primes in each lift for which
$$
 p-1=bd,\qquad d=2v\equiv1\pmod b,\qquad z=2^d
   \text{ has order }b.
$$
Here $v$ is squarefree and all its prime factors lie in the
displayed range of $q$ and avoid the missing set in $E_\eta$.
The upper bound (9) there charges each missing $q$ once for the
whole list. The additional power of 2 in the cyclotomic modulus
introduces no new ramified prime. In particular $d\mid s-\eta_s$
for every divisor $s$, by multiplicativity and oddness. No step
of the sieve needs a lower bound on $s$.

For $\eta_s=1$ one has $2^s=2z^{j_s}$ in the residue field. For
$\eta_s=-1$ one instead has
$$
 3(1+2^s)=\tfrac12 z^{-j_s}\,3(1+2z^{j_s}).
$$
Indeed $(s+1)/d\equiv s+1\equiv-j_s\bmod b$. Since $b$ is odd
and $p\equiv7\bmod8$, the multiplier is a square. All entries
are nonzero, since $p$ avoids the prime divisors of $3(2^b+1)$.
Pulling back the abstract rows by $s\mapsto j_s$ proves the
first part of (3), including when labels repeat.

For the last vector take $b=1$, $p\equiv3\bmod8$ and
$p\equiv2\bmod3$. Apply the same sieve to $\mathbb Q(\zeta_{24})$
with $H_0=2$. Here $v=(p-1)/2$ is coprime to 6. The entries are
$9$ and $9/2$ for the two signs respectively, and $(2/p)=-1$.
This gives exactly $h$. The finitely many progressions and lifts
admit common constants by decreasing $\theta$ and then $\kappa$.
A binary combination with odd pairing with a subset needs at
least one constituent row with odd pairing. This proves the claim.

For a prime root $m=r$, the two packets have conductors $r,r^2$.
If the missing mass for $r+1$ is small, the last row alone has
cumulative signs $(-,+)$, so **both** packets are nonsquares,
even when $r^2\equiv1\bmod B$. Their classes could coincide.
If the missing mass for $r-1$ is small, the same proper conclusion
holds when $r\not\equiv1\bmod B$ and $r^2\equiv1\bmod B$.
The prime and composite cases use the same ambient polynomial.

## 3. Arbitrary fixed odd core and prescribed moving factors

Here is a pointwise extension of §2. An unchanging small factor
of $m$ would violate the missing-prime condition there. We can
remove **every prime of a fixed core** from that condition.
The argument works simultaneously for several moving primes
with arbitrary fixed multiplicities. Compare the density statements
of [#917](https://github.com/porarrirr/yamamura-conjecture/pull/917),
[#923](https://github.com/porarrirr/yamamura-conjecture/pull/923),
[#924](https://github.com/porarrirr/yamamura-conjecture/pull/924)
and [#929](https://github.com/porarrirr/yamamura-conjecture/pull/929).
Here the hypotheses concern the individual prescribed factors.
There is no discarded exceptional fraction among roots satisfying them.

**Claim.** Fix an odd integer $u\ge1$ and $0<\epsilon\le1$.
Take **any sufficiently large fixed prime** $B$ depending on $u$.
There are $\theta,\kappa>0$ such that for sufficiently large $X$
the following holds. In the range of §2 let $m=uy$ with
$\gcd(u,y)=1$. Impose $E_\eta<\kappa$ only on the prime factors
of $y$. Suppose that
$$
       h\longmapsto\eta_h h\pmod B
       \quad\text{is injective on all }h\mid y^2
       \quad\text{including }1.                                 \tag{4}
$$
Then all $\tau(u^2)\tau(y^2)-1$ actual conductor classes at
$n=m^2$ are independent. In particular the Galois group is
symmetric. The constants can depend on $u,B,\epsilon$.

### 3.1. An odd valuation at indices with one large prime

For each $t\mid u^2$, for all sufficiently large primes $B$ there
exists a prime $\rho_t$ satisfying
$$
 \operatorname{ord}_{\rho_t}(-2)=tB,\qquad
 v_{\rho_t}(2^{tB}+1)\ \text{odd}.                              \tag{5}
$$
We give the argument since $t$ can have repeated prime factors.

For $t=1$, $\Phi_B(-2)=(2^B+1)/3\equiv3\bmod8$. For $t>1$ and
$B\nmid t$, the identity
$$
           \Phi_{tB}(-2)=\frac{\Phi_t(-2^B)}{\Phi_t(-2)}
$$
shows that a square value would yield an integral point with
$x=2^{(B-1)/2}$ on
$$
                    w^2=\Phi_t(-2)\Phi_t(-2x^2).
$$
Indeed take $w=\Phi_t(-2)\sqrt{\Phi_{tB}(-2)}$.
The polynomial has degree $2\varphi(t)\ge4$ and simple roots,
since the roots of $\Phi_t$ are simple and nonzero. By
[Siegel's theorem for the hyperelliptic equation](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/hyperelliptic-equation-over-function-fields/257B19914D45C19F80DE807A7239347D)
there are only finitely many such $x$. The square substitution
covers $t=3$ as well. We use only the finiteness statement, with
no numerical cutoff.

For $B$ larger than every $t$ and $2^t+1$ in this finite list,
$B$ does not divide $2^{tB}+1$ by Fermat. A prime of $t$ cannot
divide $\Phi_{tB}(-2)$ either. In characteristic $r\mid t$ the
roots of $\Phi_{tB}$ have order $tB/r^{v_r(t)}$, divisible by
$B>r$. This follows by reducing the cyclotomic quotient for the
$r$-power part modulo $r$. Every prime divisor of $\Phi_{tB}(-2)$
is therefore prime to $tB$ and has order exactly $tB$ for $-2$.
It divides no lower factor of $2^{tB}+1$. The established
nonsquareness gives (5). In particular $\rho_t>B$ and
$\rho_t\equiv1\bmod B$.

### 3.2. Independent nonzero phases over the fixed core

Let $K=\mathbb Q(\zeta_B)$, $R=K(2^{1/B})$, and set
$$
 \alpha_{t,j}=3(1+2^t\zeta_B^j),\qquad
 t\mid u^2,\quad j\in\mathbb Z/B.
$$
Let $T$ adjoin to $K$ all their square roots. Let $A$ be the
cyclotomic field of modulus
$$
 8B^2\prod_{\substack{r\mid 3\prod_{t\mid u^2}(2^{tB}+1)\\
                r\text{ odd prime},\ r\ne B}} r .
$$
The field $RAT$ is Galois over the rationals, unramified outside
the displayed support. Allow **every** action on $A$ represented by
$$
 p\equiv7\bmod8,\qquad p\equiv1+B\bmod B^2,\qquad
 p\not\equiv0,1\bmod r
$$
at the primes in the product. Fix the action
$2^{1/B}\mapsto\zeta_B 2^{1/B}$ on $R$ and take every lift to
$RAT$. The intersection $R\cap A=K$ follows as in §2.
The ramified primes are excluded from $v=(p-1)/(2B)$.
The band sieve of #949 supplies each lift at primes with $2v$
dividing $h-\eta_h$ for all $h\mid y^2$, by exactly the same
union bound as in §2. The fields and the collection of lifts are
fixed before $X$ grows.

Write $s=th$, $t\mid u^2$, $h\mid y^2$. With
$z=2^{(p-1)/B}$, the entry $3(1+2^{th})$ has the sign of
$\alpha_{t,j}$ reduced at $\zeta_B=z$, where
$$
                         j=t(\eta_h h-1)\bmod B .
$$
For negative $\eta_h$ the multiplier $2^{-t}z^{-j}$ is square.
All entries are units. Formula (4) ensures that for each $t$ the
indices are distinct and that exactly $h=1$ gives $j=0$.
The prescribed radical action fixes the labeling by the actual
$z$, using a prime above $p$ with that Frobenius.

Suppose a product of these entries involving at least one
$h>1$ is positive in every such row. Let $U$ be the corresponding
product of $\alpha_{t,j}$ in $K$. Every allowed lift fixes
$\sqrt U$. Taking ratios of lifts with fixed actions on $RA$
gives $\sqrt U\in RA$, hence $\sqrt U\in A$ by $[RA:A]=B$ odd.

Choose the largest $t$ occurring with a nonzero index $j$ in
this product. At a prime of $K$ over $\rho_t$ with
$\zeta_B^j=(-2)^{-t}$ in the residue field, this $\alpha_{t,j}$
has odd valuation. Indeed $(-2)^{-t}$ has order $B$, so that
prime exists and only this index for $t$ vanishes. Multiply
$1+2^t\zeta_B^i$ over all $i$ to obtain $1+2^{tB}$ and apply (5).
A smaller $t'$ cannot contribute since $tB\nmid t'B$. Zero
indices, even with larger $t'$, are units because $2^{t'}+1<B$.
Thus $U$ has odd valuation there.

On the other hand, the allowed actions on $A$ vary independently
at $\rho_t$. The ratios of residues different from 0 and 1
generate the whole group $\mathbb F_{\rho_t}^{\times}$. In fact
for any prescribed ratio one can avoid both forbidden unit
values in choosing the denominator since $\rho_t\ge5$. The
corresponding ratios of lifts fix $\sqrt U$ and act by the full
inertia group at $\rho_t$ on $A$, by the cyclotomic CRT
decomposition. Thus $K(\sqrt U)/K$ is unramified there. This
contradicts the odd valuation. This argument gives a negative row
for every product involving a moving column, even after adjoining
arbitrary fixed columns.

### 3.3. Return to the actual packets

The transformation in (2) is triangular over $\mathbb F_2$. If
$S$ contains any conductor not dividing $u^2$, its expansion must
use some $th$ with $h>1$, since toggling only divisors of $u^2$
could never produce that conductor. Section 3.2 and (1)–(2)
exclude its squareness.

For completeness the remaining fixed subsets are handled by
[#923, §1](https://github.com/porarrirr/yamamura-conjecture/blob/ae07eb627777df15ffd294592e65086ee9fa8899/research/strategies/power-layer-rank.md#1-local-signs-and-the-fixed-conductors)
and the adjacent harmonic calculation of
[#926](https://github.com/porarrirr/yamamura-conjecture/blob/7b1edb301a21e9dc921e71cdb23abc590c43a310/research/strategies/small-conductor-separation.md).
Here is the argument. For a nonempty fixed $S\subseteq D(u^2)$
let $a=\max S$ and $H_J=\sum_{i=1}^J X^i/i$. At $a=3$,
$\operatorname{Res}(\Phi_3,H_2)=3/4$. Otherwise
[Zsigmondy's theorem](https://doi.org/10.1017/prm.2020.6)
(Theorem 2.2 there) gives a prime $r$ of order $2a$ for 2,
so $-2$ has order $a$ and $r\ge2a+1$. For $J=2r,2r+1$,
$rH_J$ reduces to $H_2^r$ modulo $r$. Only $\Phi_a$ meets its
zero set and there is just one common root, $-2$. At its
Teichmüller lift the two scaled values differ by a term of
valuation one. Thus one product of resultants has valuation one
after scaling, and odd valuation before scaling since all
$\varphi(d)$ are even. This gives a fixed rational nonsquare for
one $J$.

For all sufficiently large $n$, a prime $p\in(n/(J+1),n/J]$
with negative symbol for that rational number exists by the
prime number theorem in fixed progressions. In this band
$L F_n$ reduces to $(L/p)H_J^p$ modulo $p$. The scaling has
square effect and the odd power preserves the sign, giving
nonsquareness for the same product of actual packets. Only
finitely many fixed subsets occur. This last step may use
**other bands** and is not an assertion that `Separates n`
holds for all the fixed columns. It completes the paper claim.

## 4. Families in the strict third quarter

For every fixed odd $u$, fixed positive multiplicities
$a_1,\ldots,a_k$ with $k\ge1$, and any prescribed signs $\eta_i$,
§3 applies to infinitely many
$$
                 m=u\prod_{i=1}^k r_i^{a_i}
$$
with distinct odd primes $r_i\nmid u$. In fact with
$A=\sum a_i$, $X=\sqrt{(8/5)2^j}$ and all sufficiently large $j$
there are $X^{k/A-o(1)}$ choices of roots constructed below in
$[X,1.01X]$. Squaring puts that whole interval strictly in the
third dyadic quarter.

Choose $B$ as in §3 with $B-1\ge N=\prod_i(2a_i+1)$, take
a generator $g$ modulo $B$, and put $w_i=\prod_{j<i}(2a_j+1)$.
Prescribe
$$
        r_i\equiv\eta_i g^{w_i}\pmod B,\qquad
        r_i\equiv\eta_i\pmod q
$$
for all but at most one prime $q$ in the range of §2, taking
$P=(\log X)^{1/3}$ and $\epsilon=1/3$. The product $V$ of the
retained primes has $\log V=O(P)$. These are reduced classes
modulo $BV$, with the moduli coprime for large $X$. The omitted
prime costs at most $P^{-\theta}$ in $E_\eta$. For
$h=\prod r_i^{c_i}$, $0\le c_i\le2a_i$, the signed residue is
$g^{\sum w_i c_i}$. Those exponents are exactly $0,\ldots,N-1$
by mixed radix expansion, proving (4).

For the prime supply let $Y=(X/u)^{1/A}$ and fix $\delta>0$
with $(1+\delta)^A<1.01$. Take the primes from
$(Y,(1+\delta)Y)$. We recall the exception removal used in
[#944, §6](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md).
Among primitive real characters of conductor at most
$\exp(c\sqrt{\log Y})$ there is at most one with a real zero
above $1-c'/\sqrt{\log Y}$ for suitable absolute constants, by
[Landau–Page as used by Maynard](https://arxiv.org/pdf/1405.2593#page=9).
If that conductor divides the original modulus, omit a prime
of it in the indicated range. It cannot divide the fixed $B$
alone for sufficiently large $Y$, by nonvanishing at 1 for the
finitely many characters. For the resulting modulus $BV$ one has
$\log(BV)=o(\sqrt{\log Y})$. Apply the
[smoothed progression formulas (11.6)–(11.7)](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf#page=83)
with a fixed nonnegative nonzero smooth weight supported in
$(1,1+\delta)$. Each possible exceptional term relative to the
main term is $O(\exp(-c'\sqrt{\log Y}))$ and there are at most
$BV$ terms. The absolute error $O(Y\exp(-c''\sqrt{\log Y}))$
and prime powers are also negligible. Thus each class supplies
$Y^{1-o(1)}$ primes. Excluding repeated primes and dividing by
at most $k!$ for repeated representations gives the claim.

For the proper version alone take $u=1$ and a fixed prime
$B\equiv1\bmod (N-1)$, possible by Dirichlet, with $g$ now of
order $N-1$. Then exactly $h=1$ and $h=n$ share the identity
label, and $h_n=0$ in the notation of §2. The vectors in (3)
leave exactly the singleton $n$ in their nonzero kernel. This
constructs examples where the specified rows suffice for every
proper subproduct while leaving the full product unresolved.
It does not assert that all other primes also fail to detect it.

## 5. Reproduction, controls and remaining obligation

Run from the repository root with Lean 4.36.0, the pinned Mathlib,
Python 3.12.16 and SymPy 1.14.0 for the standalone calculations.

```sh
lake build Yamamura.Research.DivisorSignTransfer
python3 Yamamura/Research/check_divisor_sign_transfer.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/divisor-audit.json
```

[The control script](../../Yamamura/Research/check_divisor_sign_transfer.py)
uses no asymptotic cutoff.

1. For $n=15,25,49,55,63,75$ it computes the actual integer
   resultants and checks (1) for every odd $1\le s\le n$ and
   every admissible pair. Of 422 entries, 9 vanish, 25 have
   $p\mid s$ and 352 have $s\nmid n$. Counts can overlap.
2. At the strict third-quarter roots below it constructs both
   bases, independently computing $\Phi_d(-2)$ modulo $p$ by
   Möbius products of units. It scans admissible pairs with
   $p\le15000$ in increasing order, retaining independent rows
   with positive full sign and the first row with negative full
   sign. The first group misses exactly $\{n\}$ in the cumulative
   basis and exactly the entire set in the conductor basis.
   The extra row detects that last vector.

   | $m$ | Columns | Nonempty subsets per basis | Positive rows retained | Extra $(p,e)$ |
   | --- | ---: | ---: | ---: | --- |
   | $1284263$ prime | 2 | 3 | 1 | $(223,5)$ |
   | $1289033=137\cdot97^2$ | 14 | 16383 | 13 | $(227,5)$ |

3. Take $u=3$, $B=5$, $y=r$ prime and $\eta_r=-1$. This finite
   case is checked directly. The order witnesses in (5) for
   $t=1,3,9$ are $11,331,18837001$. For the six chosen primes
   $p\equiv7\bmod8$, $d=(p-1)/5\equiv1\bmod5$, the script
   takes $r\equiv-1\bmod d$ and $r\equiv3\bmod5$. It also
   imposes $r\equiv1\bmod 2^{270}$ and uses the 470th candidate
   above $319\cdot2^{512}/3$ in the resulting progression.
   Primality of this 519-bit integer follows from
   $3^{(r-1)/2}\equiv-1\bmod r$. Every prime divisor has 3
   of order divisible by $2^{270}$, and $r<2^{540}$.
   The script compares the signed phase and direct evaluations
   on all 48 entries of the six rows and eight columns.
   They span all six moving coordinates and vanish as binary
   signs on the fixed ones. The two additional pairs $(29,214)$
   and $(83,163)$ complete rank eight, checked on all 255
   nonempty subsets. The rows were found by scanning primes
   $p\equiv431\bmod600$ satisfying the common band for
   $X=319\cdot2^{512}$, with $2^{(p-1)/5}\ne1\bmod p$ and
   $(19/p)=1$, and retaining independent phase rows.

All large finite examples have a negative full sign somewhere.
None is asserted to be residual. The kernel checks cover §1.
The signed and fixed-core distribution arguments, the use of
Siegel's theorem and the progression counts are paper candidates.
There is no uniformity as $u$ or $B$ grows. For a residual root
even after §1 has excluded every nonempty proper subproduct,
the first outstanding goal is to exclude a square product of
**all** $R_d$ by an argument that does not require a negative
second-band sign at $n$. The hypotheses giving proper separation
are themselves unproved for general residual roots.

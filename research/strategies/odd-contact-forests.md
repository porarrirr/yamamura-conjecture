# How much odd depth must survive after matching whole prime rows?

Paper argument for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The analytic estimate uses RH and Dirichlet GRH. The algebra, the finite
criterion in §4 and the examples in §6 do not. The explicit estimate has
not been connected to the external zero theorem in Lean.

## 1. Statement

Fix an odd $m\ge 1\,284\,239$, $n=m^2$, and suppose $3M/2<n<7M/4$
for the largest power $M$ of two below $n$. Write $L=\mathrm{lcm}(1,\ldots,n)$,
$A=L(1+\sum_{i=1}^n X^i/i)$, and use all conductors $d>1$ dividing $n$.
Set
$$
 R_d(Z)=\mathrm{Res}(\Phi_d,A+Z),\qquad
 F(Z)=\prod_d R_d(Z),\quad W=F(0),\quad H=\gcd(W,F'(0)).
$$
Every $R_d(0)$ is positive by complex conjugation and the unit
monomial reduction at 2. The actual discriminant is $nW/L^{n-1}$.
Write $\mathrm{sf}(W)$ for its positive squarefree representative.

Group conductors into $\mathcal D_r$ with common radical $r>1$.
For each $r\mid\mathrm{rad}(m)$, $r>1$, choose **any** prime $q=q_r\mid r$.
Put $N_q=2^{v_2(q-1)}$ and
$$
 B_r=\max\{0,\ m/(6N_q)-2\log q-4-\log(m/q)\}.
$$
Logarithms are natural. In each block, independently, one may delete any
set of primes $p\nmid 2m$ such that the rows
$$
                 (v_p(R_d(0))\bmod2)_{d\in\mathcal D_r}                 \tag{1}
$$
have even weight and are linearly independent over $\mathbb F_2$.
In particular, if each row has two entries equal to one, **any forest**
on the conductors can be deleted. More generally §3 permits deletion
of all rows that can be made zero by a common choice of masks. Tests
of consistency include information on the positions above $p$.

At $p\nmid 2m$, count the geometric roots of exact order $d$ at which
$A$ has **odd** depth, using the unique unramified lifts to characteristic
zero. Count each root once, even at depth 3 or higher. Write $k_{r,p}$
for this count over $\mathcal D_r$, setting it to zero at deleted
rows of that block. Set $k_p=\sum_r k_{r,p}$. Then

$$
 \boxed{\quad
 \sum_r B_r\ \le\ \sum_{p\nmid 2m} k_p\log p
 \ =\ \sum_{\substack{p\nmid 2m\\v_p(W)\ {\rm odd}}}\log p
          + 2\sum_{p\nmid 2m}\lfloor k_p/2\rfloor\log p
 \ \le\ \log\mathrm{sf}(W)+2\log H .\quad}                          \tag{2}
$$

The estimate holds simultaneously for **every** allowed deletion.
Even a prime with arbitrarily large multiplicity contributes nothing
to the middle expressions if all its depths are even or its rows
are deleted. The stronger per-block assertion is
$\sum_{p:k_{r,p}>0}\log p\ge B_r$. Neither expression charges
the size of an even depth at a single point.

For a composite $m$ write $s=\omega(m)$. Choose the least prime in
each $r$. If $W$ is square then even after the deletions,
$$
 \boxed{\qquad
 \log H\ \ge\ \sum_{p\nmid 2m}\lfloor k_p/2\rfloor\log p\
        \ge\ \frac{\max(1,2^s-2)}{16}\sqrt m .
 \qquad}                                                           \tag{3}
$$
This includes prime powers with composite root, with no residue
conditions on the prime factors. Indeed at most one prime dividing $m$
exceeds $\sqrt m$, so at most a single one-prime block has to be
discarded. For $s=1$ the base of a composite prime power is itself
at most $\sqrt m$. In the retained blocks $N_q\le\sqrt m$ and
$B_r\ge\sqrt m/6-3\log m-4\ge\sqrt m/8$.
For the last inequality $\sqrt m/24-3\log m-4$ is increasing here
and positive already at the stated cutoff ($\sqrt m>1133$ and
$\log(1\,284\,239)<14.1$).

At a **prime** root $m=q$ the block consists of $q,q^2$.
If $W$ is square, (2) forces a residual pairing cost at least
$B_q/2$ after deleting any *one* common odd prime or even all the
common primes sharing the same quotient in §3. For $q\equiv3\bmod4$
this gives $q/24-\log q-2$. If $N_q$ is large the bound can be zero.
The pointwise upper bound on these remaining pairs is open, even
for two layers.

The comparison is with the content and derivative bound
[#1029](https://github.com/porarrirr/yamamura-conjecture/blob/4ce85bb59ee67e668067f65fecc0f30e5ab5a555/research/strategies/radical-majority.md),
the CM projection and single-prime mask of
[#910](https://github.com/porarrirr/yamamura-conjecture/blob/087e056cedcc9b04fda250dfd45309be06b36924/research/strategies/cm-fourth-depth.md)
and the independent orientations of
[#935](https://github.com/porarrirr/yamamura-conjecture/pull/935).
Here all radical blocks admit the same argument. We lift a whole
system of rows, descend by the **last nonsquare** in one orbit,
and charge only odd-depth contacts after that erasure. We do not
assume that any individual conductor norm is a nonsquare.

## 2. A nonzero dyadic digit for every radical block

Fix $r,q,N=N_q$ and put $h=(q-1)/N$, $G=\langle g\rangle$ the Galois
group of the degree-$N$ field $E\subset\mathbb Q(\zeta_q)$.
The subgroup fixing $E$ has odd order $h$, so $E$ is totally imaginary
with complex conjugation $c=g^{N/2}$. Choose compatible roots at prime
powers and take products at relatively prime factors. Define
$$
 z_d=N_{\mathbb Q(\zeta_d)/E}(\zeta_d^{-M}A(\zeta_d)),\qquad
 z=\prod_{d\in\mathcal D_r}z_d^{b_d},
$$
where $b_d$ is **any** nonnegative integral group-ring mask of odd
augmentation. The action is multiplicative. Use the binary group ring
$R=\mathbb F_2[G]=\mathbb F_2[t]/(t^N)$, $t=1+g$. Every unit of $R$
has an odd-weight lift, for instance by taking its binary coefficients
in the group basis. The rotation by $\zeta_d^{-M}$ has norm 1 over
$\mathbb Q$ and is itself a square.

All $z_d$ are $1\bmod2$. For elements of this form put
$\ell(x)=(x-1)/2\bmod2$ in $\mathcal O_E/2$, an additive digit
under multiplication. With $\lambda=L/M$ the actual coefficients give
$$
 \zeta_d^{-M} A(\zeta_d)\equiv
 \lambda(1+2(\zeta_d^{-M/2}+\zeta_d^{M/2}))\pmod4.
$$
Indeed only denominators $M/2,M,3M/2$ survive. The scalar contribution
to $\ell(z)$ vanishes since
$\sum_{d\in\mathcal D_r}\varphi(d)/N=\prod_{l\mid r}(l^{2v_l(m)}-1)/N$
is even and every mask has odd weight.

For the nonscalar part, tracing over the $q$-power lifts gives zero
if $q^2\mid d$. At the other primes we take full traces, giving
$\mu(d/q)$ when $q$ occurs just once. Thus only $d=r$ contributes,
giving
$$
       \ell(z)=b_r(1+c)P=b_r t^{N/2}P,\qquad
       P=\sum_{u\in(\mathbb Z/q)^\times,\ u^h=1}\zeta_q^{uM/2}\bmod2. \tag{4}
$$
The conjugates of $P$ are a basis. The nonidentity $q$-th roots
are an integral basis upstairs and the coset sums have disjoint
support. Reduction from $E$ is injective since division by 2 of an
element of $E$ that remains integral upstairs is integral in $E$.
The rank is $N$. Hence (4) is nonzero for every choice of masks,
including $N=2$. A square root of $z$ would be integral and reduce
to 1 in the reduced ring $\mathcal O_E/2$ since 2 is unramified.
Its square would be 1 modulo 4. This proves $z$ nonsquare in $E$.

## 3. Simultaneous erasure

For each $p\nmid 2m$ choose one prime $P_p$ of $E$ above $p$. Form
$$
 A_{pd}=\sum_{\sigma\in G}
     (v_{\sigma P_p}(z_d)\bmod2)\sigma\in R .
$$
Each place occurs its residue degree times, so augmentation of
$A_{pd}$ gives (1). Multiplication by $b_d$ rotates and adds these
words. In particular the row of $z$ at $p$ is $\sum_d A_{pd} b_d$.
Changing $P_p$ only multiplies the row by a unit.

Let $S$ consist of any selected rows admitting a solution
$A_S b=0$ in $R$ with all $b_d$ units. In the two-column case,
all common odd primes have two unit entries and one can erase
together exactly those among them with the same $A_{p,1}/A_{p,2}$.
This includes multiple or deep contacts. At all erased rows the
unmasked rational valuation of the block is even.

For the sufficient condition in §1 start with the all-ones vector.
Modulo $t$ it solves the equations by the even-weight condition.
Row independence makes the reduced map surjective. Given a solution
through $t^i$, divide its error by $t^i$ and cancel the next digit
by adding $t^i$ times a preimage under the reduced map. This terminates
since $t^N=0$. For incidence rows of a forest, independence follows
by removing a leaf in every nonempty subforest. One can also divide
each nonzero row by the largest common power of $t$ first, choosing
any lifts of the quotients in $R$. If the resulting rows have
independent even augmentations, solving the stronger system still
kills the original rows. Zero rows are always removable.

At a prime with $k_{r,p}=0$ all entries of the row of $z$ are now
zero. For an undeleted row this follows because all original depths
are even. At an erased row it follows by construction. This remains
true under every subsequent product of conjugates.

## 4. Rational descent and the first band

Write $z_0=z$ and $z_{i+1}=z_i\,g(z_i)$. In squareclasses $z_N$
is trivial by $t^N=0$. Let $Y=z_j$ be the last nonsquare. Then
$g(Y)/Y=u^2$ and $N_{E/\mathbb Q}(u)=1$ since a CM norm is
positive on nonzero elements. By cyclic Hilbert 90, $u=v/g(v)$.
Consequently $v^2Y$ is rational. Replacing the rational representative
by a signed squarefree integer $D$, we have
$$
                  Y=D\xi^2,\qquad [E(\sqrt D):E]=2.                 \tag{5}
$$
We can assume $q\nmid D$ by multiplying by
$(-1)^{(q-1)/2}q$, a square in $E$ by the quadratic Gauss sum.
The integer $D$ is odd because $Y$ is a dyadic unit and 2 is unramified.
No assumption on a class group has entered. At every $p\nmid 2m$
with $k_{r,p}=0$, §3 gives even valuations of $Y$ at every place and
$E$ is unramified. Hence
$$
        \log |D|\le \log(m/q)+\sum_{p:k_{r,p}>0}\log p .            \tag{6}
$$
The factor $m/q$ allows for *all* ramification in the other conductors.
For $D=-1$ the left side is zero, so one must justify the quantitative
lower bound even in this case.

If $p$ is odd and $n/2<p^e<n$, reduction of $A$ gives
$(L/p^e)X^{p^e}$ modulo $p$ with a unit scalar. All powers of an
odd-order root are squares. The total scalar exponent is even by §2.
The residual product of roots lies in $E$ before reduction, by taking
their relative norms, so $z$ and every $z_i$ are unit squares locally
above $p$, by Hensel. This argument works even for $p\mid m$.
Thus every prime of $E$ over such a $p$ splits in $J=E(\sqrt D)$.

**Finite version without GRH.** Any upper bound on the right side of
(6) leaves only signed squarefree $D$ in that size range, odd,
prime to $q$, with $D\ne1$. Each must give $(D/p)=1$ at all odd
$p$ splitting completely in $E$ with a power in the first band.
If every candidate fails, that upper bound on the remaining contacts
is impossible. The value $-1$ must be tested too. In particular a
single such $p\equiv3\bmod4$ excludes that case. The finite version
does not assert that such a prime always exists.

### Explicit size under RH and Dirichlet GRH

We give the details because $q$ can be a small divisor of a mixed
root and the first band can include a power of $q$ itself.
The following is the smoothing argument of [#910, §4](https://github.com/porarrirr/yamamura-conjecture/blob/087e056cedcc9b04fda250dfd45309be06b36924/research/strategies/cm-fourth-depth.md)
at scale $n$ with $E$ fixed by the chosen factor. Both fields are
abelian over $\mathbb Q$, so only Dirichlet zeros are used.
Put $X=n/\sqrt2$, $H_0=\log(2)/4$,
$$
 w(u)=(u/X)^{-1/2}(2H_0-|\log(u/X)|)_+/(4H_0^2),\quad
 G(s)=\left(\frac{\sinh(H_0(s-1/2))}{H_0(s-1/2)}\right)^2 .
$$
The transform is $X^sG(s)$, $G(1)\ge1$, $0\le w\le4$. In the
weighted sum of $2\psi_E-\psi_J$ each odd prime-ideal power with
positive weight has norm $p^{fj}$ strictly between $n/2$ and $n$.
By the preceding splitting the two contributions cancel, also at
$q$. At 2 there is at most one rational prime power in the open
interval. The Dirichlet factorization with $2N$ signed factors bounds
its absolute contribution by $8N\log 2$.

For clarity, apply Mellin inversion to the signed sum of negative
logarithmic derivatives of the primitive Dirichlet factors. The
residue at 1 is $XG(1)$, and the common factors occur with sign
$+1$, the others with sign $-1$. The trivial zeros cost at most
$4N$, since $\sum_{j\ge0} X^{-j}G(-j)\le 2^{1/4}/(1-2/n)<2$
per factor. The contour shift can be taken at heights avoiding zeros
with logarithmic derivative $O_J(\log^2 T)$ on each fixed strip,
using the local zero count and the partial fraction expansion.
The horizontal integrals vanish by the quadratic decay of $G$.
On lines $\Re s=-k-1/2$ the functional equation and absolute
convergence on the reflected line bound the logarithmic derivatives
by $O_J(\log(2+k+|\Im s|))$, while the kernel supplies the geometric
factor $(2/n)^k$. For the standard completed zeta and zero sum see
[Grenié–Molteni, §2](https://arxiv.org/abs/1312.4463).

The nontrivial zeros cost at most $\sqrt X\sum_{\rho_J}G(\rho_J)$.
For $\rho=1/2+i\gamma$, $0\le G(\rho)\le100/(100+\gamma^2)$.
Indeed $\mathrm{sinc}^2 u\le3/(3+u^2)$ by the sine product and
$1-x\le e^{-x}$ for $|u|<\pi$, and by $1/u^2$ beyond, with
$10H_0>\sqrt3$. Pairing the zeros of the completed entire zeta
$\xi_J$ around its centre gives
$$
 \sum_{\rho_J}G(\rho_J)\le10\,\xi'_J/\xi_J(10.5)
 \le5\log|\Delta_J|+2.1+5.2N .
$$
Here $J$ has $N$ complex pairs, $\zeta'_J/\zeta_J(10.5)\le0$,
$\Gamma'/\Gamma(10.5)\le\log(10.5)$ by Jensen and
$10\log(10.5/(2\pi))<5.2$. Thus
$\sqrt X\le5\log|\Delta_J|+8N$ in the stated range. The
conductor-discriminant formula gives
$\log|\Delta_J|\le2(N-1)\log q+N\log(4|D|)$: the $N$ characters
of $E$ have conductor 1 or $q$, and the other $N$ are their twists
by the quadratic character of $D$. Rearranging gives
$$
 \log|D|\ge m/(6N)-2\log q-4 .                                     \tag{7}
$$
Combining with (6) proves the per-block lower bound. In particular
the argument does not discard a possible negative companion by fiat.

There is also a weaker asymptotic variant with a different external
input. If using [OpenAI, Theorem 1.2 and (9.8)–(9.9)](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf),
the two abelian fields lie in a cyclotomic field containing $\mu_{12}$.
Its zeta function contains theirs with entire quotient by abelian
factorization. With $\delta=10^{-6}$, use a fixed smooth nonnegative
nonzero weight supported in $(1/2,1)$ instead. The same splitting
leaves $O(N)$, whereas the signed explicit formula has a positive
main term of order $n$ with error
$O(n^{1-\delta}(\log|\Delta_J|+N))$. Thus one may replace (7) by
$c n^\delta/N-2\log q-4$ for some absolute $c>0$ and sufficiently
large $n$. This does **not** give the uniform composite bound (3).
Neither analytic input is formalized here.

## 5. From the local counts to the discriminant

For $p\nmid2m$ the roots lie in an unramified extension and are
distinct modulo $p$. Their integral depths sum to $v_p(W)$.
An erased block had even total depth at that prime, so
$k_p\equiv v_p(W)\pmod2$. Summing the per-block bounds of §4
gives the first inequality of (2), and this parity gives the equality.

Each term of $F'(0)$ omits exactly one factor. At least $k_p-1$
of the retained factors of odd depth remain whenever $k_p\ge1$.
Consequently $v_p(H)\ge\max(0,k_p-1)\ge\lfloor k_p/2\rfloor$,
also if $F'(0)=0$. This proves (2). In fact one may restrict $H$
to primes with $k_p\ge2$. If twice the remaining cost is strictly
less than $\sum_r B_r$, (2) produces an odd **rational** valuation
outside $2m$. The conductor identity and the odd-square Galois
criterion then give nonsquareness and the symmetric group.

The unresolved step is an **upper** bound on the remaining cost.
In particular the size of the norm or of its fully split part is
not such an upper bound at the required scale. A large number of
incompatible cancellations is allowed. No claim of existence or
nonexistence of residual roots is made.

## 6. Two actual triangles with the same rational incidences

For $n=9^a$ we found the following exact controls. Each is in the
third dyadic quarter. The entries give the orders of the two roots
of positive depth and a bit recording whether their projections to
order 3 differ. Every displayed depth is one. There are no additional
positive-depth roots at those primes.

| $a$ | 19 | 109 | 271 | $v_{13}(W)$ | separate second-band detector |
| ---: | --- | --- | --- | ---: | ---: |
| 2,551,018 | 3,9 · 1 | 9,27 · 0 | 3,27 · 1 | 1 | 43 |
| 43,914,383 | 3,9 · 1 | 9,27 · 1 | 3,27 · 1 | 1 | 7 |

Here $q=3$, $E=\mathbb Q(\zeta_3)$ and the only unit masks are
identity and conjugation. An edge with bit $b$ disappears exactly
when the two endpoint choices differ by $b$. Any two edges disappear
simultaneously in both cases. In the first case all three can disappear.
In the second at least one always remains. This last assertion concerns
the **ideal** rows. At all three primes the **rational** valuation
is 2 in both cases. The witness at 13 comes from conductor 3 only.

Here are the exact checks. Write $n=j p^e+b p^{e-1}+\cdots$ with
$e\ge2$. The program encloses $9^a$ between integer endpoints times
a common power of $p$, squaring and rounding outwards. Both endpoints
give the same prefix. The reduction of $p^e F_n(X)$ is
$f_j(X)^{p^e}$, $f_j(X)=\sum_{i=1}^j X^i/i$. Let $v$ be the
largest power of 3 dividing $p-1$. Roots in $\mathbb F_p$ are tested
directly. At order $v s$, $s=3^l>1$, the residue degree is $s$
by the lifting-the-exponent identity. Thus the minimal polynomial is
$X^s-x$ with $x$ of order $v$. Since the zero root can be divided
out, only $s\le j-1$ needs testing. All those remainders are nonzero.
For the rational roots $x$ use $y=x^p\bmod p^2$ so $y^p=y$.
The residue of the next digit is
$$
 \frac{f_j(y)}p+
 \sum_{\substack{1\le i\le jp+b\\ p\nmid i}}\frac{x^i}{i}\pmod p .
$$
The first sum is evaluated modulo $p^2$ before division. All
other terms of $p^e F_n$, including its constant, vanish modulo
$p^2$, and $L/p^e$ is a unit. Every checked digit is nonzero.

Both examples give **positive lower density** sets of exponents
with their respective configurations. In the torus with coordinates
$a\log_p9$ modulo one for $p=2,13,19,109,271$ and the corresponding
detector, keeping the listed prefixes is an open condition at the
seed: equality with an endpoint is impossible by coprimality and
the positive exponent of $p$. Keep $a$ in the same residue class
modulo the eventual period of $9^a$ modulo the detector minus one,
which exists by the Chinese remainder theorem and is already active
at the seed. Along this progression the return times to any such
neighbourhood have bounded gaps. Indeed the closure of the forward
orbit from zero of the progression step is a compact subgroup
(recurrence at zero follows by pigeonholing multiples, so the
inverse lies in the closure). Finitely many backwards translates
of the neighbourhood of zero cover that subgroup by compactness
and density. This argument requires no independence of logarithms.
Both families are outside the residual set.

The [checker](../../Yamamura/Research/check_odd_contact_forests.py)
also tries every higher-coefficient lift of the two rows 110, 011
at $N=2,4$ with prescribed all-ones augmentation. All 262,208
systems admit a simultaneous lift. The two exponents above are
individual controls, with no exhaustive claim on an exponent range.

## 7. Verification boundary

[OddContactForests.lean](../../Yamamura/Research/OddContactForests.lean)
proves lifting over a ring with nilpotent principal kernel, extraction
of a rational class by iteration in a cyclic 2-extension with no
norm $-1$, and simultaneous preservation of erased words. The combined
theorem requires the residue surjection, the digit obstruction and
the word identities as hypotheses. [OddContactBudget.lean](../../Yamamura/Research/OddContactBudget.lean)
checks the weighted parity step and the implication for the actual
discriminant and Galois group given the table, column parities,
block bounds and a strict upper bound on the cost. The interpretation
of the table, cyclotomic calculations, prime estimates and infinite
families are paper arguments. The graph retains the two witness tasks.

Run with Python 3.12.16 (standard library) and Lean 4.36.0.

~~~sh
python3 Yamamura/Research/check_odd_contact_forests.py
lake build Yamamura.Research.OddContactForests Yamamura.Research.OddContactBudget
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/contact-imports.json
~~~

# Near-quadratic unmatched mass at completely split primes only

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
graph node `odd-prime-witness`. Paper proof, not a Lean result.
The point here is to delete **every nonsplit rational prime at all
depths before measuring the remaining mass**. We apply the short
coefficient window from [#447](https://github.com/porarrirr/yamamura-conjecture/pull/447)
to a different element, using
[#885](https://github.com/porarrirr/yamamura-conjecture/pull/885)'s
signed-depth filter in the upper field and
[#811](https://github.com/porarrirr/yamamura-conjecture/pull/811)'s
relative splitting. This works for every sufficiently large odd prime
root, not only almost all roots or a prescribed dyadic quarter.

## 1. What survives

Let $q\ge5$ be prime, $n=q^2$, $N=\varphi(n)$, $L=\operatorname{lcm}(1,\ldots,n)$,
$A=L(1+\sum_{j=1}^n X^j/j)$ and $a_d=A(\zeta_d)$ for $d=q,n$.
Let $R_d$ denote the positive absolute norm and $E_d$ the norm after
deleting the ideal $(a_d,\overline{a_d})$ from $(a_d)$, as in #447.
Thus at each prime ideal the remaining exponent is the positive part
of the difference of depths at that place and its complex conjugate.
The $a_d$ are units at $q$ by the unique maximal denominator.
The deleted norm is square: pair conjugate places, and use the even
residue degree at fixed unramified places.

For a rational integer $m>0$ write $m_*$ for its part on primes
$p\equiv1\bmod n$ and set
$$
 U=\frac{(E_n)_*}{\gcd((E_n)_*,(E_q)_*)},\qquad
 B=2^{\omega(q-1)-1}.
$$
Then
$$
 \boxed{\displaystyle\liminf_{q\to\infty}
              \frac{B\log U}{n^2}\ \ge\ \frac18.}                 \tag{1}
$$
In particular $\log U\ge n^{2-o(1)}$. If $R_qR_n$ is a square,
then $U$ is a square, since at every retained prime the two exponents
have the same parity. No nonsplit or below-degree prime can contribute
to $U$.

## 2. An anti-invariant element with split support

Let $K=\mathbf Q(\zeta_n)$, $O=\mathbf Z[\zeta_n]$, $a=a_n$.
For each prime $\ell\mid q-1$ choose $u_\ell$ of order $\ell$
in $(\mathbf Z/n)^\times$, and write $\sigma_u(\zeta_n)=\zeta_n^u$.
The order stays $\ell$ modulo $q$, since the reduction kernel is a
$q$-group. Define
$$
 \Delta=\prod_{\ell\mid q-1,\ \ell\text{ prime}}(1-\sigma_{u_\ell}),
 \quad \gamma=\prod_\ell(1-u_\ell)\in(\mathbf Z/n)^\times,
 \quad \alpha=a^\Delta,
$$
where application of the group ring is multiplicative. The factor at
2 is $1-\text{conjugation}$, so every complex image of $\alpha$ has
absolute value 1.

Every prime occurring in $(\alpha)$ lies over $p\equiv1\bmod n$.
Indeed if $\operatorname{ord}_q p>1$, the cyclic decomposition group
contains one of the $\sigma_{u_\ell}$, annihilating the valuation
vector. The remaining possible nonsplit case is $p\equiv1\bmod q$,
$p\not\equiv1\bmod n$. Here $p$ cannot divide $R_n$, as follows.
For $p\le n$, we have $p>q$, and modulo $p$ only the terms of degrees
$jp$ with $1\le j\le\lfloor n/p\rfloor<q$ survive. The $p$th power
of a primitive $n$th root has degree $q$ over $\mathbf F_p$, ruling
out a zero. For $p>n$, put $y$ primitive of order $n$ and $x=y^q$.
As $x\in\mathbf F_p$ and $y$ has degree $q$, vanishing would force
$$
 \sum_{j=0}^{q-1}\frac{x^j}{qj+s}=0\quad(1\le s<q).
$$
Clearing denominators as a polynomial in $s$ gives degree $\le q-2$
since $\sum x^j=0$, with nonzero value at 0. This is impossible.

Write $(\alpha)=I_+I_-^{-1}$ in coprime integral ideals. With
$\mathcal N$ denoting ideal norm, $\mathcal N I_+=\mathcal N I_-$.
At each split rational prime the positive mass of
$\operatorname{div}(a/\bar a)$ is exactly its exponent in $E_n$.
Each additional difference of two translates at most doubles positive
mass, because positive and negative masses are equal on the fibre.
It follows that
$$
 \log\mathcal N I_-\le B\log (E_n)_*.                       \tag{2}
$$

## 3. The height lower bound survives the filter

For every first-band prime $n/2<p<n$, $a\equiv(L/p)\zeta_n^p\bmod pO$
is a unit. The zero augmentation of $\Delta$ removes the scalar, so
$$
 \alpha\equiv\zeta_n^{\gamma p}=Y^{2p}\pmod {pO},
 \qquad Y=\zeta_n^{\gamma/2},
$$
with division by 2 in the exponent modulo $n$. Congruences of fractions
are in the semilocalization at $p$. Fix $0<\eta<1/2$, put
$k=\lfloor(1/2-\eta)N\rfloor$, and use the map
$(P,Q)\mapsto P(Y)\alpha+Q(Y)$, with both degrees $<k$.
It is injective over $\mathbf Q$ for large $q$. In fact the prime
number theorem supplies a first-band $p_0$ with
$k\le 2p_0-n\le N-k$. Reduction then sends the $2k$ columns to
distinct members of the power basis $1,Y,\ldots,Y^{N-1}$; clear
denominators and remove any common $p_0$-power from a putative relation.

Write $M$ for the product of first-band primes and
$$
 w_p=\max(0,k-\min(2p-n,2n-2p)),\qquad W=\prod_{p\mid M}p^{w_p}.
$$
Modulo $p$ the two cyclic intervals of powers overlap in $w_p$ places,
so the image modulo all first-band primes has cardinality at most
$M^{2k}/W$. The grid $0,\ldots,\lfloor M W^{-1/(2k)}\rfloor$
in each input coordinate is larger. Subtract two colliding points:
$\beta=(P(Y)\alpha+Q(Y))/M$ is nonzero and belongs to $I_-^{-1}$.
This follows at primes over $M$ by the congruences, elsewhere by the
denominator of $\alpha$. At every embedding,
$|\beta|\le2k W^{-1/(2k)}$. The nonzero ideal $(\beta)I_-$ is integral,
whence
$$
 \log\mathcal N I_-\ge N\left(\frac{\log W}{2k}-\log(2k)\right).
$$
By partial summation against $\vartheta(x)=x+o(x)$,
$\log W=k^2/2+o(n^2)$ for fixed $\eta$ (two triangles each of base
$k/2$ and height $k$). Letting $\eta$ tend to zero yields
$\liminf(\log\mathcal N I_-)/n^2\ge1/8$.
Now $\log E_q\le(q-1)\log(L(1+H_n))=O(n^{3/2})$ where $H_n$
is the harmonic sum. Since $B=n^{o(1)}$, by the elementary divisor
bound, (2) proves (1).

## 4. What fully split pairs can pay

Let $a_P=(v_P(a)-v_{\bar P}(a))_+$ at primes above $p\equiv1\bmod n$.
For $X\ge n$, the entire clipped contribution satisfies
$$
 C(X):=\sum_{\substack{p\le X\\p\equiv1\bmod n}}\!
       \sum_{P\mid p}\min(a_P,\lfloor X/p\rfloor)\log p
       \ll X n^{-1/3}\log X\,(1+\log(X/n)).                   \tag{3}
$$
Indeed, at most $O(n^{2/3})$ places per prime are active by the
single-polynomial Stepanov bound of
[#430](https://github.com/porarrirr/yamamura-conjecture/pull/430):
each is a distinct primitive contact in characteristic $p>n$.
Then sum $1/p$ over the larger list of integers $1+jn$ for
$1\le j\le X/n$. This argument does not need a prime distribution
theorem in arithmetic progressions.

For $X=n^{7/3-\epsilon}$ with any fixed $0<\epsilon<4/3$, the
right side is $o(n^2/B)$. Thus (1) forces
$$
 \sum_{p\equiv1\bmod n}\sum_{P\mid p}
       (a_P-\lfloor X/p\rfloor)_+\log p
       \ge (1/8-o(1))\,n^2/B.                                 \tag{4}
$$
The entire budget from pairing distinct odd places **at $p\le X$**
is at most $C(X)$, even with arbitrarily deep repetitions: the cost
$2\lfloor\#\{P:a_P\text{ odd}\}/2\rfloor$ is bounded by the number
of active places. There is no even residue-degree source at these
split primes. Unlike the all-prime cutoff $n^{11/6-\epsilon}$ of
[#451](https://github.com/porarrirr/yamamura-conjecture/pull/451),
the larger exponent here is for a sector shown independently to carry
near-quadratic mass after deleting **all** nonsplit and lower overlap.

**Remaining obstruction.** A square is still possible by this argument
if deep powers at split places, or repeated or paired places over
$p>X$, supply (4). Neither a global upper bound on these costs nor a
guaranteed odd total valuation is proved. In particular a large
signed-depth projection need not have any nonzero parity.

## Reproduction

Run `python3 Yamamura/Research/check_fully_split_surplus.py`. Python
3.12.16, standard library. For every prime $5\le q\le31$ the checker
tests the filter on all 3035 residue classes with nontrivial reduction
in $(\mathbf Z/q)^\times$, and the actual first-band reductions and
window overlaps at all 275 pairs $(q,p)$. For $q=5,7$ it additionally
computes the exact denominator ideal norm by integer lattice indices
(693 and 5996 bits), checks the finite window inequality, and checks
every prime divisor below 100000 for splitting. These are finite
controls, not a factorization or a proof by enumeration.


## 5. Stronger bound from Frobenius differences

Keep all notation from §2, and let \(D=\operatorname{den}(\alpha)\) be its denominator ideal. Let \(M=\prod_{n/2<p<n}p\). Both differences below are zero modulo every \(pO_{(p)}\) for \(p\mid M\). The denominator ideals are coprime to \(M\) because all first-band primes are units in all the factors.

First, \(\alpha\) is not a root of unity. The unique term having the maximal \(q\)-power in its denominator occurs at \(j=n\); hence \(a/(L/n)\equiv1\bmod qO_{(q)}\), and \(\alpha\equiv1\bmod qO_{(q)}\). Of the roots of unity \(\mu_{2n}\) in this cyclotomic field only 1 has that congruence: the normalized \(q\)-adic valuation of \(1-\xi\) for a nontrivial \(q\)-power root is at most \(1/(q-1)\), and the negative of a \(q\)-power root is \(-1\) on reduction at the prime above \(q\). But \(\alpha\ne1\), since a first-band prime exists and there its reduction \(\zeta_n^{\gamma p}\) is a primitive \(n\)-th root.

Put \(\delta=\alpha^2-\sigma_2\alpha\). If \(\delta=0\), iteration yields \(\alpha^{2^j-1}=1\) for \(j=\operatorname{ord}_n(2)\), a contradiction. By the first-band congruence in §3 and clearing denominators,
\[
(\delta)D^2\sigma_2D\subseteq MO.
\]
All conjugates of \(\delta\) have absolute value at most 2. Thus
\[
3B\log (E_n)_*\ \ge\ 3\log \mathcal ND\ \ge\ N(\log M-\log 2).
\]
Subtracting \(B\log E_q=o(n^2)\), as above, proves \(\liminf B\log U/n^2\ge 1/6\).

There is a stronger two-denominator difference when an odd prime \(\ell\ge5\) divides \(q-1\). Write \(u=u_\ell\); let \(\Delta'\) replace \(u\) by \(u^2\) and set \(\alpha'=a^{\Delta'}=\alpha\,\sigma_u\alpha\). Because \(u^2\) still has order \(\ell\), §2 gives the same bound \(B\log (E_n)_*\) for \(\log\mathcal N D'\), with no extra factor of 2. The exponent \(1+u\) is a unit modulo \(n\), and \(\delta'=\alpha'-\sigma_{1+u}\alpha\) has the required first-band zeros. It is nonzero: otherwise the operator \(1+\sigma_u-\sigma_{1+u}\) kills \(\operatorname{div}\alpha\). On any complex character its eigenvalue is \(1+\chi(u)-\chi(1+u)\), which is nonzero: \(|1+\chi(u)|=1\) would require a primitive cube root, while the order of \(\chi(u)\) divides \(\ell\). Hence the divisor of \(\alpha\) would be zero, and the unit with all complex absolute values 1 would be a root of unity by Kronecker. Now
\[
(\delta')D'\sigma_{1+u}D\subseteq MO,\qquad
2B\log (E_n)_*\ge N(\log M-\log 2).
\]
The resulting liminf is at least \(1/4\) in this subfamily. In both cases the constants go into (4) with no change to the clipping argument. This is unconditional **exact depth**, not a lower bound on odd support; even powers and inter-place pairing above the cutoff still must be controlled. This appendix is a paper proof (not Lean-checked).


### Above-degree mismatch for almost every fixed orientation

In the lower field \(E=\mathbf Q(\zeta_q)\), put \(a_0=A(\zeta_q)\), \(b=N_{K/E}(a)\), and \(s_P(c)=v_P(c)-v_{\bar P}(c)\). For an orientation \(t\in(\mathbf Z/q)^\times\), set
\[
 C_t=\tfrac12\sum_{\substack{p>n\\p\equiv1\bmod n}}\sum_{P\mid p}
      |s_P(a_0)-s_P(\sigma_t b)|\log p.
\]
For \(t\ne v\), form \(\beta=(\sigma_t b/\sigma_v b)^\Delta\), now taking the same filter in the lower field. Its denominator is supported at \(p\equiv1\bmod n\): the filter kills nonsplit primes of the lower field and \(q\) is a unit; a prime \(p\equiv1\bmod q\) but not \(1\bmod n\) cannot divide \(R_n\) by §2. Starting with the conjugation factor, the triangle inequality gives \(\log\mathcal N\operatorname{den}(\beta)\le B(C_t+C_v)\). Every conjugate of \(\beta\) has modulus 1. At a first-band prime the upper norm is \((L/p)^q\zeta_q^p\) on reduction, so \(\beta\equiv\zeta_q^{\gamma(t-v)p}\). This is nontrivial; at \(q\) the normalized inputs are units congruent to 1 modulo \(q\), so \(\beta\) is not torsion by the same argument as above.

Applying the three-denominator Frobenius difference gives \(B(C_t+C_v)\ge(q-1)(\log M-\log 2)/3\). The two-denominator variant improves the divisor 3 to 2 when a prime \(\ell\ge5\) divides \(q-1\): use the same filter with \(u^2\) replacing \(u\), and use the same signed-depth triangle inequality to bound its denominator. Thus **at most one fixed orientation** can have \(C_t<(1/12-o(1))q^3/B\) (or \(<(1/8-o(1))q^3/B\) in the stated subfamily). All of this mismatch occurs strictly above the degree. This does not control varying orientations chosen separately at each prime, and it does not convert weighted signed depths into parity.

On this same split support, the clipped sum below \(Y\) is at most
\[
\frac{(q-1)Y\log Y}{2n}\bigl(1+\log(Y/n)\bigr):
\]
there are \((q-1)/2\) inverse pairs above \(p\); count at most \(\lfloor Y/p\rfloor\) per pair and sum over all integers \(p=1+jn\). With \(Y=q^{4-\epsilon}\), this is \(o(q^3/B)\). Hence for every fixed orientation except possibly one, the lower bound on signed mismatch survives after this clipping; it must be paid by larger split primes or deeper repetitions, not by the small-shallow range. This last refinement is also exact depth only.

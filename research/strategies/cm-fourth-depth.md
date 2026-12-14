# A signed CM half-product and a second, mod-four obstruction

Paper proof candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
This concerns the actual constant 1 at a prescribed prime square. Compare
[#868](https://github.com/porarrirr/yamamura-conjecture/pull/868),
[#889](https://github.com/porarrirr/yamamura-conjecture/pull/889),
[#894](https://github.com/porarrirr/yamamura-conjecture/pull/894).
This is **not** a proof of the conjecture. The integer depth surplus of #897 alone is not a parity witness.

## What is new

Use the full dyadic-degree **CM** field, not just a real quotient that splits at 2.
There is no condition on the order of 3. We use the monomial reductions in the first band and at the ramified prime, not dyadic marks alone (compare [#686](https://github.com/porarrirr/yamamura-conjecture/pull/686)). For each variable orientation mask, including
one that erases an arbitrarily designated common odd rational prime, there are two alternatives under a putative square.

* At the first nonzero binary row order $s\le m$ one obtains a nontrivial **rational** squarefree companion, signed at the boundary $s=m$.
* If all rows are deeper, the half-product is **minus** a square. Under Dirichlet GRH, at residual sizes this forces **both** mod-four mismatch products $D_+,D_-$ of the original rational norms to have log-size at least $q/(10\,2^{1/4})-3$. They are supported only on primes split in the CM quotient, and at least one avoids any designated common odd prime. This branch unconditionally needs an odd number of nonsplit primes with odd depth after division by the lower residue degree, which must be divisible by four. Under the same GRH hypothesis it also requires $(q-1)/N < 2^{1/4}(10\log q+14)$. The local proofs and the obstruction conditional on finding a first-band prime power are unconditional; GRH is only used for the stated uniform size and supply estimates.

A mod-four mismatch in this statement does not imply that the original discriminant valuation is odd.

## 1. Objects and the dyadic calculation

Let $q\ge5$ be prime, $n=q^2$, $M$ the greatest power of two below $n$, $3M/2<n<7M/4$, $L=\operatorname{lcm}(1,\dots,n)$,
$A(X)=L(1+\sum_{j=1}^n X^j/j)$.
Write $q-1=Nh$ with $N=2m$ a power of two and $h$ odd. Assume $h>1$, automatic at residual sizes: for $q-1\ge8$ a power of two the square is below the third quarter.
Let $E$ be the degree-$N$ subfield of $\mathbf Q(\zeta_q)$, $g$ a generator of its Galois group and $c=g^m$ complex conjugation; $K=E^+$.
Set
$$
 a=N_{\mathbf Q(\zeta_q)/E} A(\zeta_q),\qquad
 b=N_{\mathbf Q(\zeta_n)/E} A(\zeta_n),\qquad
 R=N_{E/\mathbf Q}a,\quad S=N_{E/\mathbf Q}b,\quad W=RS .
$$
All these are units above $2,q$ by the unique maximal denominator terms. The rational norms are positive. By the conductor reduction the rational discriminant is $(q/L^{(n-1)/2})^2 W$.
Fix **any** nonnegative integral group-ring mask $B=\sum B_j g^j$ of odd weight $w=\sum B_j$; set $z=a b^B$, $N_{E/\mathbf Q}z=RS^w$. Exponents of group-ring elements denote products of conjugates.

At an unramified dyadic unit define
$\lambda(u)=(u^2/\mathrm{Frob}_2(u)-1)/2\bmod2$ using the Frobenius lift in $E$ or a cyclotomic overfield.
It is additive for multiplication and commutes with the Galois action. For $e=(L/M-1)/2\bmod2$ and $x$ of order $q$ or $q^2$, the three surviving terms at $M/2,M,3M/2$ modulo 4 give
$$\lambda(A(x))=e+x^M+x^{-M}.$$
Indeed after removing $(L/M)x^M$ the unit is $1+2(x^{-M/2}+x^{M/2})\bmod4$.
Let $H\subset(\mathbf Z/q)^\times$ have order $h$, and $P=\sum_{u\in H}\zeta_q^{Mu}\bmod2$.
The orbit of $P$ is a normal basis of $\mathcal O_E/2$: the $q-1$ nonidentity powers are an integral basis of the cyclotomic field, the orbit sums are disjoint, reduction from $E$ is injective, and the dimensions match.
The upper geometric sums vanish because each fibre contains all $q$ relative roots. Thus, writing $t=1+g$ in $\mathbf F_2[G]=\mathbf F_2[t]/t^N$,
$$
 \lambda(a)=e+t^mP,\quad \lambda(b)=e,\quad
 \lambda(z)=t^mP,\qquad
 Y=\prod_{i=0}^{m-1}g^i z,\quad \lambda(Y)=t^{N-1}P=1 .
$$
Here $1+c=t^m$ and $\sum_{i<m}g^i=t^{m-1}$, and the full basis sum is $-1=1\bmod2$.

At an odd prime $p$ with $P_0=p^k\in(n/2,n)$, reduction of $A(x)$ is $(L/P_0)x^{P_0}$. Both relative products of the root-of-unity factors are trivial. In the lower field this uses $\sum_{u\in H}u=0\bmod q$ since $h>1$; upstairs the sum of all $q$ lifts over $H$ is zero modulo $q^2$. Consequently, writing $C=L/P_0$,
$$
 a\equiv C^h,\quad b\equiv C^{qh},\quad
 z\equiv C^{h(1+qw)},\quad Y\equiv C^{mh(1+qw)}
 \pmod {p\mathcal O_E}.
$$
The last two are nonzero rational squares and all conjugates of $z$ have the same reduction. This is entirely about the prescribed harmonic coefficients.

## 2. The signed row dichotomy

For each rational prime $p\ne q$ choose a place $\mathfrak p$ of $E$ above it. Index the binary depths $v_{g^i\mathfrak p}(z)\bmod2$ by $g^i$, **repeating** places to give a length-$N$ word $V_p$. The order in $t$ is independent of the choice of place. Let
$s=\min_p\operatorname{ord}_t V_p$ with zero assigned $N$. The augmentation of each word is the rational norm parity, because every place occurs its residue degree times. Hence $W$ square implies $s\ge1$.
For any prime of odd valuation in $R$ (which would also be odd in $S$), the words of $a,b$ there are both units of this chain ring. Taking the mask $B$ equal modulo 2 to their quotient erases that prime entirely. This works regardless of the number of contacts or the individual depths.

We use the odd narrow class number of $K$. Indeed any even narrow class group would give, by the 2-group action on quadratic characters, a nonzero invariant character. The corresponding quadratic extension of $K$ would be Galois over the rationals and unramified at all finite places over $K$. Inertia at $q$ has index two in this total group (total ramification in $K$), hence is normal; its fixed field would be quadratic over the rationals and unramified at every finite prime, impossible. The signature exact sequence and the unit theorem then give full unit signatures; every totally positive element of $K$ with even ideal is a square.

**Case $s<m$.** Take $Z_s=z^{t^{N-1-s}}$ using the binary representative of the exponent. It contains the factor $1+c$ with no overlapping exponents, hence belongs to $K$ and is totally positive. All its words are zero or the all-ones word, with the latter precisely for
$$
 d=\prod_{\operatorname{ord}_t V_p=s}p>1 .
$$
Every nonsplit prime of residue degree $f$ has a repeated word divisible by $t^{N-N/f}$, thus here all the displayed primes split in $E$. Since $Z_s/d$ has even ideal (also in $K$, as only $q$ can ramify and it is a unit), it is a square in $K$. Also $\lambda(Z_s)=0$, so $d\equiv1\bmod4$.

**Case $s\ge m$.** Now $(1+c)V_p=0$, so $z\bar z$ is a square in $K$ by the same argument. As $gY/Y=\bar z/z=(\sqrt{z\bar z}/z)^2$, the squareclass of $Y$ descends to $\mathbf Q$. In detail, if $gY/Y=r^2$ then $N_{E/\mathbf Q}r=1$, since its square is 1 and the CM norm is positive. Cyclic Hilbert 90 gives $r=v/(gv)$, so $v^2Y$ is rational. Consequently
$$
 Y=d\xi^2\quad (\xi\in E^\times)
$$
for a signed squarefree rational integer $d$. We can and do choose $q\nmid d$, since $\sqrt{(-1)^{(q-1)/2}q}$ lies in $E$. Also $2\nmid d$ since $Y$ is a dyadic unit and $E$ is unramified at 2.
The words of $Y$ are $t^{m-1}V_p$, so
$$
 |d|=\prod_{\operatorname{ord}_t V_p=m}p,\qquad d\equiv3\bmod4 .
$$
The congruence follows from $\lambda(Y)=1$. Factors in this product have residue degree at most two in $E$. If $s=m$ the product is nontrivial. If $s>m$ it is empty, and therefore **$d=-1$**. For $N=2$ this last case is impossible even without a first-band hypothesis: at $q$, $z=Y$ reduces to a square by monomial reduction at $j=q^2$ and even total exponent, whereas $-1$ is a nonsquare there.

In all cases $d$ is a quadratic residue modulo any odd prime split in $E$ with a power strictly in the first band, by the reductions in §1. Thus even a single such prime $3\bmod4$ excludes $s>m$.

## 3. The fourth-depth consequence if $s>m$

Assume $W$ square. Define positive integers and squarefree products
$$
 T_0=\sqrt{RS},\qquad T_1=T_0 S,\qquad
 D_+=\operatorname{sf}(T_0),\qquad D_-=\operatorname{sf}(T_1).
$$
They are coprime to $2q$. Their supports are respectively
$v_p(R)+v_p(S)\equiv2\bmod4$ and $v_p(R)-v_p(S)\equiv2\bmod4$. In particular a designated common odd rational prime enters exactly one of them, not both.

If $s>m$, then $Y=-\xi^2$. Put $T=\sqrt{RS^w}=T_0 S^{(w-1)/2}$. We have
$\xi\bar\xi=T$ since $(\xi\bar\xi)^2=Y\bar Y$ and the CM product is positive.
If $p\equiv3\bmod4$, $(p/q)=-1$ and $p^k\in(n/2,n)$, Frobenius of $p$ generates $G$; since $N\ge4$, $m$ is even. In the residue field of degree $N$ this forces
$$
 T\equiv \xi^{p^m+1}
     = (-Y)^{(p^m+1)/2}
     \equiv -C^{mh(1+qw)}\pmod p .
$$
In the last step the exponent is odd, and the positive scalar power is a square in $\mathbf F_p^\times$. Hence $T$ is a nonsquare modulo $p$. As $S$ is a square unit there, **both $T_0,T_1$ are nonsquares**.

The following exact support statement does not require the auxiliary $p$. Replace $B$ by $B+2$ if necessary; $s$ is unchanged, and the two possible $T$ squareclasses then give both $D_+,D_-$.
The high row condition means $V_p$ lies in $t^{m+1}=(1+c)t$. Thus it is repeated under $c$, and its first half has even sum. At residue degree $f\ge4$, the rational depth of $z$ is a multiple of 4 automatically. At $f=2$ the sum of the first half counts each distinct depth once, so again the rational depth is a multiple of 4. At $f=1$, if each pair of conjugate depths is equal modulo 4, their total is twice the first-half sum and again divisible by 4. Consequently each prime in either $D_\pm$ is split in $E$ and, with the corresponding mask lift, some inverse pair of actual projected depths differs by **2 modulo 4**, not just by a nonzero integer.

### An additional obstruction away from the fourth-depth supports

In fact **for every $s\ge m$**, the sign of the companion is intrinsic:
$$
 T_0\equiv\operatorname{sgn}(d)\pmod q .
$$
At the unique place above $q$, reduction at $j=q^2$ gives
$Y\equiv (L/n)^{mh(1+qw)}=1$ and $S\equiv1$ in $\mathbf F_q$, since
$mh=(q-1)/2$. Conjugation acts trivially on this residue field. Thus
$d\,\xi\bar\xi\equiv1$, whereas positivity gives $T=|d|\xi\bar\xi$
and $T=T_0S^{(w-1)/2}$. In particular all masks reaching $m$ have
the same sign.

For $p\mid W$ put $r_p=\operatorname{ord}_q(p)$. By decomposition in the
two full cyclotomic fields $r_p\mid v_p(W)$; the upper residue degree is
a multiple of $r_p$. The residue degree $f$ in $E$ is the 2-part of
$r_p$. If $f=1$ then $p^{v_p(W)/2}=1\bmod q$. For $f>1$ the same
power equals $(-1)^{v_p(W)/r_p}\bmod q$, since
$p^{r_p/2}=-1\bmod q$. If $s>m$ then $T_0\equiv-1\bmod q$ and
the degree-two contribution is trivial: $4\mid v_p(W)$ at $f=2$
by the preceding argument (take $w\equiv1\bmod4$). Therefore
$$
 \#\{p\mid W: 4\mid r_p,\ v_p(W)/r_p \text{ odd}\}
 \quad\text{is odd.}
$$
This forces nonsplit support disjoint from **both** $D_\pm$, not
merely the split mismatches. In particular if all actual contact
primes have $4\nmid r_p$, every odd-weight mask must have $s\le m$.
The displayed primes have **even** ordinary valuation; this does
not witness nonsquareness of $W$. Compare the conjugation-pair
accounting in [#868, §2](fixed-prime-pair-removal.md).

## 4. Explicit quantitative conclusions under Dirichlet GRH

Here $q\ge10^6$. For the companion of §2 use $J=E(\sqrt d)$, a quadratic extension of $E$ since $d\ne1$ and $q\nmid d$; $J/\mathbf Q$ is abelian, totally complex, degree $2N$. One has
$$
 \log|d|\ \ge\ \frac{q}{5\,2^{1/4}N}-2\log q-3.
$$
For $d=-1$ more precisely $h<2^{1/4}(10\log q+14)$.
Moreover, if $s>m$ then
$$
 \boxed{\log D_+,\ \log D_-\ \ge\ q/(10\,2^{1/4})-3 .}
$$

Here are details to control the constants. Put $x=q^2/\sqrt 2$, $H=\log 2/4$,
$w_0(u)=(u/x)^{-1/2}(2H-|\log(u/x)|)_+/(4H^2)$ and
$F(v)=(\sinh(H(v-1/2))/(H(v-1/2)))^2$. Its Mellin transform is $x^vF(v)$; $0\le w_0\le4$ and its support is the first band with both endpoints zero. Use the standard smoothed explicit formula for Dedekind zeta or its Dirichlet factors (see [Grenié–Molteni §2](https://arxiv.org/pdf/1312.4463#page=3), and the analogous calculation in #894): shift the integral of the negative logarithmic derivative times this transform to the left. The pole contributes $xF(1)\ge x$. Each nontrivial zero contributes its transformed value with negative sign. For any primitive Dirichlet factor the total absolute contribution of trivial zeros, including a zero at the origin, is at most 2 since $x^{-j}F(-j)\le 2^{1/4}(2/q^2)^j$. The compact triangular kernel gives quadratic decay on vertical lines, and the shift can be made along the usual zero-avoiding heights.

For $2\psi_E(w_0)-\psi_J(w_0)$ the nontrivial zeros are bounded in absolute value by
$\sqrt x\sum_{\rho_J}F(\rho_J)$, as the common factors occur once with opposite sign to the others. At odd prime powers $p^k$ contributing to the weight, $p$ is unramified (the factors of $d$ divide $W$, a first-band unit). Unless $p^k$ acts trivially on $E$ the coefficient is zero. If it does, then either $k$ is even, or $p$ splits in $E$ and $d$ is a square there. Hence it acts trivially also on $J$, and the coefficient is again zero. At most one power of 2 contributes, with absolute weighted contribution at most $8N\log2$ by the Dirichlet factor expansion. There are $2N$ trivial-zero sums.

For $\rho_J=1/2+i\gamma$, $0\le F(\rho_J)\le100/(100+\gamma^2)$: use $\operatorname{sinc}^2 u\le3/(3+u^2)$ (Euler's sine product for $|u|<\pi$, the trivial bound outside), and $10H>\sqrt3$. Logarithmic differentiation of the completed entire zeta at $10.5$ gives
$$
 \sum_{\rho_J} F(\rho_J)\le10\,\xi'_J/\xi_J(10.5)
 \le 5\log\Delta_J + 2.1+5.2N.
$$
Use the functional equation to pair zeros about the central line, $\Gamma'/\Gamma(10.5)\le\log10.5$ by Jensen, $10\log(10.5/(2\pi))<5.2$, and $\zeta'_J/\zeta_J(10.5)\le0$. Thus
$\sqrt x\le5\log\Delta_J+7N$ for $N\ge2$. By conductor-discriminant
$\log\Delta_J\le2(N-1)\log q +N\log(4|d|)$,
proving the first assertions.

For the last assertion apply the same estimate to $\mathbf Q(i,\sqrt D)$, $D>1$ odd squarefree. At unramified prime powers select a sign pair $(a,b)$ by the unnormalised indicator
$1+a\chi_{-1}+b\chi_D+ab\chi_{-D}$, using the primitive characters. If no odd prime power in the interval has that pair, and no prime factor of $D$ has a power there, the same argument with $N=2$, $\Delta=16D^2$ gives
$\sqrt x\le 5\log(16D^2)+14$, so $\log D\ge q/(10\,2^{1/4})-3$.
First use $D=q$, signs $(-,-)$. The inequality fails for $q\ge10^6$, hence a prime power exists; its exponent is odd and its base meets the hypothesis of §3 (here $q\equiv1\bmod4$). This proves $D_\pm>1$. Next use $D=D_+$ and $D_-$ separately with signs $(+,-)$. No such prime power exists: the exponent would be odd, $p\equiv1\bmod4$, and any square root of $RS^w$ reduces to a signed square by §1, hence a square. This proves both bounds.

## 5. Scope and remaining obligation

The abstract Hilbert 90 descent, the rotation identity, high binary row implication, finite-field negative norm, and elementary depth arithmetic are checked in [the companion Lean file](../../Yamamura/Research/CMFourthDepth.lean). The cyclotomic input, narrow class argument, explicit formula and their integration are paper results, not a formal endpoint. No whole-repository replay is claimed.

The unresolved step is still to rule out, for every actual residual root, simultaneous survival of the rational companions for all masks, or the exceptional mod-four supports above. In particular large even-depth mass, even when located at distinct split rational primes, need not give an odd valuation of $W$.

## 6. Reproduction

From the project root, with Mathlib and Lean 4.36.0 and Python 3.12.16:

```sh
lake env lean -DwarningAsError=true Yamamura/Research/CMFourthDepth.lean
python3 Yamamura/Research/check_cm_fourth_depth.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The standard-library control exhausts all binary words of lengths 2, 4,
8, 16; all depth vectors modulo four of lengths 2, 4, 8 satisfying the
high-row hypothesis with each admissible repetition; finite-field
negative-norm scalar checks at primes below 300; and the sign accounting
on all nonzero residue classes, with square-compatible depths of the
form $r_p k$ for $1\le k\le 8$, at primes $5\le q\le199$. The six actual strict-Q3 roots $7,29,41,59,83,113$ check the dyadic
formula and monomial reductions at every odd first-band prime power, not a
general exclusion. No new residual root is certified. The full verifier
is separate from the targeted Lean check and the numerical controls.

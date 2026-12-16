# Multilinear interpolation across harmonic bands at mixed conductors

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
graph node `odd-prime-witness`. This is a paper argument. We use the
signed-depth filter of [#885](https://github.com/porarrirr/yamamura-conjecture/blob/c8eccdd30715316ac3640e877f415d57bcf408e2/research/strategies/split-signed-depth-independence.md)
and the upper-field setup of [#897, §§1–2 and 5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md).
The gain comes from forcing high multiplicity in **many** prime bands
with one polynomial and proving it is nonzero on the actual input by
a further band. The general theorem in §3 also applies to
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
For any fixed number $s$ of distinct roots whose orders all tend to
infinity, the logarithm of the common ideal norm of their harmonic
values is at most $(1/s+o(1))n\varphi(n)$. Section 7 sums the pairwise
bound over all layers. Compare [the single-band estimate #447](https://github.com/porarrirr/yamamura-conjecture/pull/447).

## 1. Result

Let $q\ge5$ be prime, $n=q^2$, $N=\varphi(n)$, $Z$ a primitive
$n$th root, $K=\mathbb Q(Z)$, $O=\mathbb Z[Z]$. Put
$$
 f_j(T)=\sum_{a=1}^j T^a/a,\qquad
 L=\operatorname{lcm}(1,\ldots,n),\qquad A=L(1+f_n),\qquad
 B=2^{\omega(q-1)-1}.
$$
Here $\omega$ counts distinct prime divisors. For $d=q,n$ put
$a_d=A(\zeta_d)$ with $\zeta_n=Z$, $\zeta_q=Z^q$. In $\mathbb Q(\zeta_d)$
write $R_d=|N_{\mathbb Q(\zeta_d)/\mathbb Q}a_d|$ and
$$
 E_d=\mathcal N\big((a_d)\,((a_d)+(\overline{a_d}))^{-1}\big).
$$
These are positive integers, since at $q$ the sole surviving term of
$A$ is $(L/n)X^n$. The exponent left at a prime ideal $P$ in the
definition of $E_d$ is $(v_P(a_d)-v_{\bar P}(a_d))_+$. Write $m_*$
for the part of $m$ on rational primes $p\equiv1\bmod n$. Define
$$
 U=\frac{(E_n)_*}{\gcd((E_n)_*,(E_q)_*)}.
$$

**Theorem.** Along every sequence of primes $q\to\infty$ on which
$\omega(q-1)$ is bounded,
$$
 \boxed{\displaystyle \liminf \frac{B\log U}{n^2}\ \ge\ \frac12.} \tag{1}
$$
The bound is unconditional and uses no dyadic-quarter assumption. In
particular this also treats the case in which $2,3$ are the only
possible prime divisors of $q-1$. Combining that case with the
two-denominator estimate of #897 §5 gives a uniform lower bound
$1/4$ for the liminf over **all** primes.

The bound counts exact depths. If $R_qR_n$ is square, then $U$ is
square, because over a completely split prime the deleted conjugate
depths have even total, and removing the minimum of two exponents of
the same parity leaves an even exponent. The estimate does not
exclude this. A bound on repeated or paired contributions is still
needed for a parity conclusion.

## 2. Filter and denominator

Let $\mathcal L$ be the set of odd primes dividing $q-1$. For each
$\ell\in\mathcal L$ choose $u_\ell$ of order $\ell$ in
$(\mathbb Z/n)^\times$. Any choices of these orders suffice.
For $I\subseteq\mathcal L$ put
$h_I=\prod_{\ell\in I}u_\ell$, $\epsilon_I=(-1)^{|I|}$.
There are $B$ subsets, and $h_\varnothing=1$. With
$\sigma_u Z=Z^u$, set
$$
 \alpha=\prod_I
 \left(\frac{\sigma_{h_I}a_n}{\sigma_{-h_I}a_n}\right)^{\epsilon_I},
 \qquad D=\operatorname{den}(\alpha)
   =\prod_P P^{\max(0,-v_P(\alpha))}.
$$
Every complex conjugate of $\alpha$ has modulus one. We recall why
$$
                    \log\mathcal N D\le B\log(E_n)_*.             \tag{2}
$$
At any $p\ne q$ with $\operatorname{ord}_q p>1$, the decomposition
subgroup in the cyclic Galois group contains $-1$ or one of the
$u_\ell$, since a prime divisor of $\operatorname{ord}_q p$ also divides
$q-1$. The operator $(1-\sigma_{-1})\prod_\ell(1-\sigma_{u_\ell})$
therefore kills the depth vector. The prime $q$ is a unit place for
$a_n$.

If $p\equiv1\bmod q$ but $p\not\equiv1\bmod n$, a primitive $n$th
root $y$ has degree $q$ in characteristic $p$. For $p<n$, we have
$p>q$ and $A(y)$ reduces to $(L/p) f_{\lfloor n/p\rfloor}(y^p)$,
which cannot vanish by that degree. For $p>n$, put $x=y^q\in\mathbb F_p$.
Vanishing would force $\sum_{j=0}^{q-1} x^j/(qj+s)=0$ for
$1\le s<q$ by the independence of $1,y,\ldots,y^{q-1}$. Clearing
the denominators in the variable $s$ gives a polynomial of degree
at most $q-2$ since $\sum x^j=0$, and its value at zero is
$\prod_{j=1}^{q-1}qj\ne0$. This is impossible. Consequently only
$p\equiv1\bmod n$ contribute to $D$. Each factor in $\alpha$
has denominator norm on this support exactly $(E_n)_*$, by
conjugation, and denominator exponents are subadditive. This proves (2).

## 3. Simultaneous intersection at mixed conductors

In §§3–6 allow arbitrary integers $n\to\infty$, with $Z,K,O,L,A$
as above and $N=\varphi(n)$. Take a fixed number $b$ of pairwise
distinct roots $Z^{t_1},\ldots,Z^{t_b}$ of orders tending to infinity.
Write $a_v=A(Z^{t_v})$. Each satisfies
$$
          \log|\mathcal N(a_v)|=(1+o(1))Nn .
$$
Indeed $\log L=(1+o(1))n$ by the prime number theorem. For $z^n=1$
summing a geometric series under the integral gives
$$
 F_n(z)=1+\int_0^1(1-x^n)\frac{z}{1-xz}\,dx,\qquad
 1-\log 2\le |F_n(z)|\le1+\sum_{i=1}^n 1/i .
$$
For the lower bound use $\operatorname{Re}(z/(1-xz))\ge-1/(1+x)$
for $0\le x<1$.

**Theorem.** Fix $s\ge2$ pairwise distinct monomials $H_1,\ldots,H_s$
in $b$ variables, with coefficient 1 and the same total degree $D\ge1$. Let
$G=\sum_{l=1}^s (H_l(a_1,\ldots,a_b))$ be the ideal gcd in $O$. Then
$$
 \boxed{\displaystyle
    \limsup\frac{\log\mathcal N G}{Nn}\le D-1+\frac1s.}           \tag{3}
$$
Here and below $D$ as a degree is local to this argument, separate
from the denominator ideal of §2.

* Using the $s=b$ individual variables gives $1/s$ on the right.
  In particular inverse pairs and pairs from different conductors are allowed.
* For a ratio $H_1/H_2$ its denominator ideal is $(H_2(a))G^{-1}$.
  Thus its log norm is at least $(1/2-o(1))Nn$ by (3) with $s=2$.
  Apply this at $n=q^2$ to the positive and negative parts of the
  product in §2. The $2B$ shifts $\pm h_I$ are distinct by the coprime
  orders of their generators. For bounded $B$ the exponents are fixed
  after indexing by subsets and passing to a subsequence with constant
  $B$. Since $N/n\to1$ and $B\log E_q\le B(q-1)\log(L(1+\sum_{i\le n}1/i))
  =O_B(qn)$, (2) gives (1). This step requires a bounded number of
  monomials and factors, with no uniformity in that number.

## 4. Specialization at the actual roots

### Bounded orders

Pass to a subsequence approaching the limsup in (3). By diagonal selection
assume for each $v\in\mathbb Z^b$ that $Z^{v\cdot t}$ is eventually
a fixed root of unity or has order tending to infinity. This uses
only finiteness of roots of bounded order. Write $\Lambda_0$ for
the subgroup in the first case. It is saturated, since a bounded
order for a fixed power implies a bounded order for the root.
It has finitely many generators, so the eventual values on
$\Lambda_0$ lie in $\mu_m$ for a fixed $m$ dividing $n$ eventually
(take their least common multiple). Since $\mathbb Z^b/\Lambda_0$
is free, extend this character to $\mathbb Z^b$ with values in
$\mu_m$. Let $\eta_v$ denote the images of the standard basis vectors.

The basis vectors have nonzero images in $\mathbb Z^b/\Lambda_0$
because all the orders tend to infinity. Choose an integer-valued functional
on this quotient with nonzero values $d_v$, separating distinct
images and with some $d_v>0$. If two basis vectors have the same
image, then $\eta_v\ne\eta_{v'}$ since $t_v\ne t_{v'}\bmod n$.
Thus the pairs $(d_v,\eta_v)$ are distinct.

We use the following short-relation fact (Mann's theorem). If a vanishing sum of $h$ roots of unity with nonzero
rational coefficients has no proper nonempty vanishing subsum, the
order of every quotient of two roots divides $\prod_{p\le h}p$.
To see this, divide by one root and let $D$ be the lcm of the
orders of the resulting roots. For $p^a\Vert D$ group by writing the roots as products of $p^a$th and $m'$th roots
and collecting the terms with each given $p^a$-component, where $m'=D/p^a$. The resulting polynomial
over $\mathbb Q(\zeta_{m'})$ cannot be zero: otherwise a nonempty
group is a vanishing subsum, and at least two groups occur by the
definition of $D$. The minimal polynomial of a primitive $p^a$th root over
$\mathbb Q(\zeta_{m'})$ is $\Phi_{p^a}$ since the cyclotomic degrees
multiply. Divisibility by $\Phi_{p^a}$ makes its coefficients
constant on each class modulo $p^{a-1}$. Each such class of terms
is therefore a vanishing subsum. Only one class can occur, the
class of zero because one normalized root is 1. Hence $a=1$
by the definition of $D$ and at least $p$ terms occur. This proves
the fact. In particular, a fixed finite set of roots with pairwise
quotients of orders tending to infinity is eventually linearly
independent over $\mathbb Q(\mu_m)$: expand each coefficient in a
fixed power basis and apply the fact to a minimal subsum. The number
of terms is bounded, multiplying by $m$th roots preserves divergence
of quotient orders between groups, and a single power basis is
independent.

### Affine choices of units

Take $p_1<p_2<\dots$ to be the primes exceeding
$\max(m,|d_1|,\ldots,|d_b|,2)$ and set $\lambda_i=p_i-1$.
In particular $\sum_{i\le k}\lambda_i=O_{m,d}(k^2\log(2k))$ by
the prime number theorem. Fix $k$. We may choose $a=a(n)$ modulo $n$ such that $m\mid a$,
all $w_i=1+\lambda_i a$ for $i\le k$ are units, and
$$
 Z^{(x+a y)\cdot t}\text{ has order tending to infinity
 whenever } (x,y)\notin\Lambda_0\times\Lambda_0
 \quad (x,y\in\mathbb Z^b\text{ fixed}).                         \tag{4}
$$
Only finitely many pairs are needed for the chosen polynomial.
For a proof choose $a$ uniformly among the classes satisfying the
divisibility and unit conditions, always nonempty since $a=0$
works. For any $D\mid n$, the probability of one prescribed class
modulo $D$ is $O_{m,k}(D^{-1/2})$. Indeed the choices are independent
over prime powers by CRT. At a prime $\ell\nmid m$ at most $k$
residues modulo $\ell$ are forbidden. For $\ell>2k+2$, at least
$\sqrt\ell$ residues remain, and subsequent digits are free.
At the finitely many other primes, a bounded number of initial
digits may be constrained, with the rest free. This proves the
bound by multiplication.

For $y\in\Lambda_0$, the $a y$ term is trivial eventually. Otherwise
let $D_n$ be the diverging order of $Z^{y\cdot t}$. An order at most
$H$ on the left of (4) forces the $H!$th power to be 1, restricting
$a$ to at most one class modulo $D_n/\gcd(D_n,H!)$. Its probability
tends to zero. A finite union bound and diagonal choice give (4).

For every fixed integer polynomial $C(\mathbf T,\mathbf U)$ we now have
$$
 C((\eta_v Y^{d_v})_v,(Y^{d_v})_v)\ne0
 \ \Longrightarrow\
 C((Z^{t_v})_v,(Z^{a t_v})_v)\ne0\quad\text{eventually}.         \tag{5}
$$
Group exponents modulo $\Lambda_0\times\Lambda_0$. Within a group,
the ratios of terms without coefficients are the same constant
$m$th roots in both substitutions by construction. At least one
grouped coefficient in $\mathbb Q(\mu_m)$ survives. Between groups
the quotient orders tend to infinity by (4), so the independence
proved above gives (5).

## 5. Independence of partial sums as sequences

Fix $m\ge1$ and finitely many distinct pairs $(c,\eta)$ with nonzero
integers $c$ and $\eta^m=1$. Treat $Y$ as an indeterminate. We claim
that no nonzero polynomial over $\mathbb C(Y)$ in the sequences
$$
                S_{c,\eta}(h)=f_{mh}(\eta Y^c)
$$
vanishes identically for all sufficiently large positive integers $h$.

In fact work over $F=\mathbb C(Y)(h,T)$, evaluated at $T=Y^{mh}$.
Every nonzero element is defined and nonzero for all large $h$:
clear denominators and use that the different powers of $T$ give
disjoint intervals of $Y$-exponents eventually, with nonzero
polynomial coefficients in $h$. The forward shift $\sigma$ acts by
$h\mapsto h+1$, $T\mapsto Y^m T$ and fixes $\mathbb C(Y)$.
Its constant field is exactly $\mathbb C(Y)$. Indeed the coefficient
$g_c(h)$ of $T^c$ in the Laurent expansion of an invariant at $T=0$
satisfies $Y^{mc}g_c(h+1)=g_c(h)$. A nonzero rational function of
$h$ has shift ratio tending to 1 at infinity, forcing $c=0$.
A rational function of period 1 is constant by considering poles
and then degree.

The increments are
$$
 b_{c,\eta}=\sigma S_{c,\eta}-S_{c,\eta}
     =T^c\sum_{v=1}^m\frac{\eta^vY^{cv}}{mh+v}.
$$
No nontrivial $\mathbb C(Y)$-linear combination is $\sigma g-g$
for $g\in F$. Taking the $T^c$ coefficient would give
$$
 Y^{mc}g_c(h+1)-g_c(h)
     =\sum_{v=1}^m\frac{Y^{cv}\sum_\eta u_{c,\eta}\eta^v}{mh+v}
$$
with $u_{c,\eta}\in\mathbb C(Y)$. In any class of finite poles
modulo integer translation, the left side has either no poles or
at least two: the two extreme translates of the poles of $g_c$
cannot cancel. This may be checked over an algebraic closure of
$\mathbb C(Y)$. The right side has at most one per class, so all
its numerators vanish. The Vandermonde matrix on the distinct
$\eta$ at fixed $c$, using successive powers starting at 1, gives
$u_{c,\eta}=0$ for every pair.

If a relation over $F$ held eventually, choose one $Q(\mathbf X)$
of smallest leading monomial in graded lexicographic order and
normalize its leading coefficient to 1. The polynomial
$(\sigma Q)(\mathbf X+\mathbf b)-Q(\mathbf X)$ is another eventual
relation with smaller leading monomial unless zero, so it is zero.
The top homogeneous part $Q_D$ therefore has constant coefficients,
and $D\ge1$ by the injectivity just proved. In degree $D-1$ we get
$$
    \sigma Q_{D-1}-Q_{D-1}=-\sum_{c,\eta} b_{c,\eta}
                                     \partial_{c,\eta} Q_D .
$$
Some monomial on the right has a nonzero vector of derivative
coefficients in characteristic zero. Comparing that coefficient
contradicts the increment calculation. This proves the claim.

## 6. Interpolation and norm bound

Take the data of §4. Use $k$ blocks of variables $X_{i,l}$, $1\le i\le k$,
$1\le l\le s$. For each $j$ define a comparison array in $2b$
independent variables $\mathbf T,\mathbf U$ by
$$
 B_{j,i,l}=H_l\big((j! f_j(T_v U_v^{\lambda_i}))_{v=1}^b\big).
$$
Fix $J\ge1$ and $0<\rho<(s-1)/s$, and put $r=\lfloor\rho k\rfloor$.
Allow exactly the $s^k$ monomials choosing one variable from each
block. There is a nonzero integer polynomial $P$ in these monomials
such that at each comparison array $1\le j\le J$, all derivatives
of orders $<r$ in variables with $l<s$ vanish, including order zero.
Indeed the nontrivial conditions select distinct blocks and one of
$s-1$ variables in each, giving at most
$$
 J\,\operatorname{poly}(k)\sum_{u<r}\binom{k}{u}(s-1)^u
$$
rational linear equations. The polynomial factor bounds the number
of coefficients after substitution, since the total degree is at most
$DJ\sum_{i\le k}(1+\lambda_i)$ in a fixed number of variables.
The sum is at most $((1+(s-1)x)x^{-\rho})^k$ for
$x=\rho/((s-1)(1-\rho))<1$. This base is strictly below $s$, so
for large fixed $k$ a nonzero rational solution exists and we clear
denominators. Equivalently, after setting $X_{i,s}=1$ in $P$, the
result has multiplicity at least $r$ at the array of ratios
$B_{j,i,l}/B_{j,i,s}$ for $l<s$. Indeed the original derivative is the
corresponding derivative in ratios multiplied by the product of the
reference entries in all unselected blocks.

For some fixed $j_*>J$, the polynomial
$C=P((B_{j_*,i,l})_{i,l})$ is nonzero at the first substitution of (5).
At this substitution the arguments of $f_j$ become $\eta_v Y^{p_i d_v}$.
All pairs $(p_i d_v,\eta_v)$ are distinct, because $p_i$ cannot divide
$p_{i'}d_{v'}$ if $i\ne i'$. Restrict $j$ to multiples of $m$ and
cancel $(j!)^{kD}$. Substituting the distinct $H_l$ in each block
takes different monomials of $P$ to different monomials in disjoint
blocks of the sequences of §5. Thus the sequence claim applies.
By (5) the integer polynomial $C$ is also nonzero at the actual
cyclotomic substitution for all sufficiently large $n$ on the
subsequence.

### Retained primes

For $j\in\{1,\ldots,J,j_*\}$ take $n/(j+1)<p\le n/j$ and discard
$p\mid n$. For each prescribed order $d$, ensure that $f_j$ is a
unit at every primitive $d$th root at all places above $p$. If
$d\le\sqrt n$, omit the primes dividing the absolute norm in
$\mathbb Q(\zeta_d)$ of $j! f_j(\zeta_d)$. The latter is nonzero
eventually since $\varphi(d)>j$, and its logarithm is $O_j(\varphi(d))$
by bounding each conjugate. If $d>\sqrt n$, omit primes with
$\operatorname{ord}_d p\le j$. These occupy $d^{o(1)}$ residue classes
because the number of solutions to $x^u=1$ among units modulo a prime
power is at most $2u$, including powers of 2, and
$\omega(d)=o(\log d)$ by $d\ge\omega(d)!$. Thus at most
$(1+n/d)d^{o(1)}$ integers are discarded in this case. A primitive
root of order $d$ at a retained prime then has degree $>j$ over
$\mathbb F_p$. Either way the discarded log mass is $o(n)$.
For the product $M_j$ of the retained primes the prime number theorem gives
$$
                  \log M_j=(1/(j(j+1))+o(1))n .                 \tag{6}
$$

### Divisibility

Define $\theta=P((\sigma_{w_i}H_l(a_1,\ldots,a_b))_{i,l})\in O$.
At a retained prime $p$, work in $O_{(p)}=O\otimes\mathbb Z_{(p)}$.
As $p^2>n$, we have $A(X)\equiv(L/p)f_j(X^p)\pmod p$. All entries of
the actual array are units locally and reduce to the $\sigma_p$-translates
of the comparison array at $(Z^{t_v},Z^{a t_v})_v$, multiplied by the
common unit $(L/(p\,j!))^D$. This follows from $w_i=1+\lambda_i a$.

Thus $\theta\ne0$ for all sufficiently large $n$. Otherwise at $j_*$,
apply $\sigma_p^{-1}$ to the congruence and use $O\cap pO_{(p)}=pO$.
The nonzero integral value $C((Z^{t_v})_v,(Z^{a t_v})_v)$ would lie in
$M_{j_*} O$. Its absolute norm is at most $\|C\|_1^N$ by the sum of
absolute coefficients, contradicting (6) since $C$ is fixed.

At $j\le J$, divide each block by its last entry. The ratios differ
from the corresponding translated comparison ratios by multiples of
$p$. The exact multilinear expansion about those ratios has zero
coefficients below order $r$ by construction. Multiplying back by
the unit reference entries gives $\theta\in p^r O_{(p)}$.
Each monomial lies in $\prod_i\sigma_{w_i}G$, an ideal coprime to all
retained band primes. Therefore
$$
  (\theta)\subseteq
          \left(\prod_{j\le J}M_j^r\right)\prod_{i\le k}\sigma_{w_i}G.
$$
All conjugates of $\theta$ are bounded by
$\|P\|_1(L(1+\sum_{u\le n}1/u))^{kD}$. Taking norms, using (6)
and $\log L=(1+o(1))n$ gives
$$
 \limsup\frac{\log\mathcal N G}{Nn}
     \le D-\frac{\lfloor\rho k\rfloor}{k}\left(1-\frac1{J+1}\right).
$$
Let $k\to\infty$, $\rho\uparrow(s-1)/s$ and $J\to\infty$ in that order.
All specialization constants are chosen before the limit in $n$.
This proves (3).

## 7. Aggregate mass and the uniform split bound

For odd $n$ now use the definition of $E_d$ in §1 at every $1<d\mid n$,
with $A$ always formed at degree $n$. Taking the two inverse roots of
order $d$ and exponents $1,-1$, the denominator ideal norm in the full
field is $E_d^{\varphi(n)/\varphi(d)}$ by extension of ideals. The ratio consequence of (3) gives
$\log E_d\ge(1/2-o(1))n\varphi(d)$ whenever $d\to\infty$.
For each fixed error tolerance the bound is uniform beyond a fixed
conductor cutoff, since a sequence violating it with diverging $d$
would contradict the theorem. The sum of $\varphi(d)$ at bounded
conductors is bounded independently of $n$. Using
$\sum_{d\mid n}\varphi(d)=n$ yields
$$
 \liminf_{n\to\infty,\ n\ \mathrm{odd}}\frac{1}{n^2}
          \sum_{1<d\mid n}\log E_d\ge\frac12.
$$

Return now to the prime square $n=q^2$ of §§1–2. When $\ell\ge5$ divides $q-1$, the two-denominator
argument of #897 §5 runs as follows. Replace $u=u_\ell$ by $u^2$
to obtain $\alpha'=\alpha\,\sigma_u\alpha$, which satisfies (2)
with its own denominator $D'$. At the first band
$\alpha\equiv Z^{\gamma p}$, where $\gamma=2\prod_\ell(1-u_\ell)$
is a unit modulo $n$. Thus $\delta=\alpha'-\sigma_{1+u}\alpha$
vanishes modulo every first-band prime. Here $1+u$ is a unit.

If $\delta=0$, the operator $1+\sigma_u-\sigma_{1+u}$ annihilates
$\operatorname{div}\alpha$. It is invertible on every finite union
of prime orbits over $\mathbb C$, because for a character $\chi$
the equality $|1+\chi(u)|=1$ would require a primitive cube root.
Hence $\alpha$ is a global unit, necessarily a root of unity since
all its complex absolute values are one. But $\alpha\equiv1\bmod qO_{(q)}$
by the unique denominator of maximal $q$-order. Of the roots
$\pm Z^a$ only 1 has this congruence: a nontrivial $q$-power root
$\xi$ satisfies $v_q(1-\xi)\le1/(q-1)$ for $v_q(q)=1$, and a
negative root reduces to $-1$ at the ramified place. The first band
excludes $\alpha=1$. Therefore $\delta\ne0$. Its absolute conjugates
are at most 2, and $(\delta)D'\sigma_{1+u}D\subseteq M_1O$ gives
$2B\log(E_n)_*\ge N(\log M_1-\log2)$. Here $B=q^{o(1)}$ by the
elementary divisor bound, so the lower overlap is negligible again.
Together with (1) in the complementary case, this yields the
uniform $1/4$ bound.

The first unresolved task is to exclude the possibility that all of
this split mass is paid by repetitions at a single place or pairs at
different places over the same prime. Neither this proof nor the
height inequality shows that some $v_p(U)$ is odd. No finite prefix,
formal declaration or selected route changes here.

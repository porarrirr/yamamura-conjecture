# Nonsplit valuations and inverse moments of the split contribution throughout prime-power towers

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
and [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
Paper proof candidate for prime and prime-power roots. We use the block
interpolation idea of [#925, §6](https://github.com/porarrirr/yamamura-conjecture/blob/6459dc3bf962c5d6269a9a1c1fbf554ac56fbdcd/research/strategies/multilinear-harmonic-bands.md)
and a truncated version of [#897, §5](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md).
We supply the arguments used here. The new points are a uniform estimate
for growing subgroups, including valuations at primes above the degree,
and a bound for every fixed inverse moment, simultaneously along
an entire tower. No GRH is needed.

## 1. Statements

Let $q$ be an odd prime, $\nu\ge1$ an integer, $n=q^{2\nu}$, $N=\varphi(n)$,
$L=\operatorname{lcm}(1,\ldots,n)$,
$f_j(X)=\sum_{b=1}^j X^b/b$, $A=L(1+f_n)$.
Write $Z=\zeta_n$, $K=\mathbb Q(Z)$, $O=\mathbb Z[Z]$,
$a=A(Z)$ and $\sigma_t Z=Z^t$ for units $t\bmod n$.
For $1<d\mid n$ put $a_d=A(\zeta_d)$ with $\zeta_d=Z^{n/d}$.
In $\mathbb Q(\zeta_d)$ define
$$
 R_d=|N_{\mathbb Q(\zeta_d)/\mathbb Q}(a_d)|,\qquad
 E_d=\mathcal N\big((a_d)((a_d)+(\bar a_d))^{-1}\big).
$$
Here $\mathcal N$ denotes absolute ideal norm. The integers are
positive since $a_d\equiv L/n\not\equiv0\pmod{q}$ in the ring of
integers, by the unique denominator divisible by $q^{2\nu}$.
Let $m_*$ retain the part of a positive integer $m$ supported at
$p\equiv1\bmod n$ and set
$$
 V=\prod_{1<d<n,\ d\mid n} E_d,\qquad
 U=U(q,\nu)=\frac{(E_n)_*}{\gcd((E_n)_*,V_*)},\qquad
 S=S(q)=\lfloor(\log q)^{1/8}\rfloor.
$$

**Theorem 1.** For all sufficiently large primes $q$, uniformly
over all integers $\nu\ge1$ and odd primes $\ell\mid q-1$,
$$
 T_\ell(q,\nu):=\frac1{n^2}
 \sum_{p\ne q,\ \ell\mid\operatorname{ord}_q p}
                 v_p(R_n)\log p
 \ll \frac1{\min(\ell,S)}.                                      \tag{1}
$$
The sum includes every prime meeting the order condition, with its
full multiplicity.

**Theorem 2.** For any fixed real $r>0$, on primes $X<q\le2X$
with the uniform probability measure,
$$
 \mathbb E_X\!\left[\left(\sup_{\nu\ge1}
             \frac{q^{4\nu}}{\log U(q,\nu)}\right)^r\right]\ll_r 1
 \qquad(X\to\infty).                                             \tag{2}
$$
In particular, for each $\delta>0$ and all sufficiently large $X$,
a proportion at least $1-\delta$ have $\log U\ge c_\delta n^2$
simultaneously for every $\nu\ge1$, with a positive constant
independent of $X,\nu$. There is no restriction on the number of
prime divisors of $q-1$ in (2). At $\nu=1$ the integer $U$ agrees
with the one in #897 and #925. The estimate averages over all prime
bases. It cannot be used to discard a zero-density residual set.

If the full product $\prod_{1<d\mid n}R_d$ is square then $U$
is square. Indeed, conjugate places over a split prime occur in
distinct pairs, so passing from $R_d$ to $E_d$ removes an even
exponent there. The exponents in the top layer and the product of
the lower layers have the same parity, and subtracting their minimum
leaves an even exponent. Thus (2) concerns the size available for cancellation
and repetition. It does not prove an odd valuation.

## 2. Selecting arguments without small additive relations

For $4\le s\le S$, put $k=\lceil100s^2\log s\rceil$.
Let $H\ge 2$ be an integer with $\log H=O(k)$, the implied
constant fixed. For any prime $\ell\mid q-1$ with $\ell\ge s+2$,
there exist $s$ elements $t_1,\ldots,t_s$ of the order-$\ell$
subgroup of $(\mathbb Z/n)^\times$ with
$$
 \sum_{i=1}^s b_i t_i\not\equiv0\pmod q
 \quad(0<\max_i|b_i|\le H,\ b_i\in\mathbb Z).                    \tag{3}
$$
Here and below $q$ is sufficiently large uniformly in $s$ and $\nu$.
Reduction modulo $q$ preserves this subgroup's order since its
kernel has order a power of $q$.

We first give the algebraic estimate used for this selection. Let
$\alpha\ne0$ be algebraic of degree $d\le s$ and not a root of
unity. Some conjugate at an archimedean or finite place satisfies
$\log |\alpha|\ge (\log 2)/(16s^2)$, where $|p|_p=p^{-1}$.
For a nonintegral number a coefficient of its monic minimal polynomial
has absolute value at least $p$ for some finite place, so the
root bound follows from the elementary symmetric expressions. For
an algebraic integer let $R$ be the largest modulus of its
conjugates $\alpha_i$, hence $R\ge1$. Choose a prime
$4d<p<8d$ by Bertrand's postulate. The conjugates $\alpha_i^p$
are distinct, since otherwise the extension
$\mathbb Q(\alpha)/\mathbb Q(\alpha^p)$ has degree $e>1$
coprime to $p$. If $b$ is the relative norm of $\alpha$, then
$b^p=(\alpha^p)^e$. Bézout gives a $p$-th root of
$\alpha^p$ in $\mathbb Q(\alpha^p)$, so $\mathbb Q(\alpha)$
contains a primitive $p$-th root, impossible since $p-1>d$.
The two sets are disjoint since a conjugacy $\alpha_i^p=\alpha_j$
would give torsion by iteration. Their monic polynomials in
$\mathbb Z[X]$ agree modulo $p$ by Frobenius. The cross
resultant is divisible by $p^d$, on substituting the first set into
the difference of the polynomials and taking the norm. Both internal
Vandermonde products have absolute value at least 1 by integrality of
the nonzero discriminants. Hadamard's inequality on the columns of
the combined Vandermonde therefore gives
$$
 p^d\le (2d)^d R^{p d(2d-1)}.
$$
This proves the estimate.

Take a generator of the order-$\ell$ group and denote its reduction
modulo $q$ by $u$, still of order $\ell$. Use either successive
powers with exponents $0,1,\ldots,s-1$ or those exponents times
$D=\lceil100s^2\log(2sH)\rceil$. If both choices fail, there are
nonzero integer polynomials $P,Q$ of degree less than $s$ and
coefficient height at most $H$, with $P(u)=Q(u^D)=0\bmod q$.
As $H<q$, some primitive irreducible factor $g$ of $P$
vanishes at $u$. Its roots are nonzero and not roots of unity.
Otherwise $g=\pm\Phi_m$ and $u^m=1$, giving
$\deg g=\varphi(m)\ge\ell-1\ge s+1$. The coefficient sum
$\|g\|_1\le2^s sH$ follows by bounding it by $2^s$ times
Mahler measure and using multiplicativity and Jensen's formula for
$P$. The resultant of $g$ and $Q(X^D)$ is divisible by
$q$. If nonzero, the logarithm of its absolute value is at most
$$
 sD\log(2^s sH)+s\log(sH)
 =O(s^7(\log s)^2)=o(\log q)
$$
by the Sylvester matrix bound. Thus each root $\alpha$ of $g$
satisfies $Q(\alpha^D)=0$. At the place just found,
$|\alpha^D|>2sH$, whereas every root of $Q$ has modulus at most
$2sH$ at any place by the leading coefficient bound. This proves (3).

## 3. A finite specialization that detects every block polynomial

Put $m=2^k$, $e=k(k+1)/2$ and $J=em^2+m$. Among the integers
$J\le j<2J$, take $j_*$ maximizing
$\sum_{n/(j+1)<p\le n/j}\log p$. Since $\log J=O(k)=o(\log q)$,
the prime number theorem on $(n/(2J),n/J]$ and averaging give
$$
 \sum_{n/(j_*+1)<p\le n/j_*}\log p\gg n/J^2.
$$
Take $H=j_* e$ in (3). The following $m$ univariate polynomials
are linearly independent over $\mathbb C$.
$$
 \prod_{i\in I} f_{j_*}(Y^i),\qquad I\subseteq[1,k].       \tag{4}
$$
To see this first replace each $f_{j_*}(Y^i)$ by
$g_i(Y)=-\log(1-Y^i)$ at zero. The $g_i$ have no nonzero
polynomial relation over the constants. Continuation around a
primitive $a$-th root adds $-2\pi\sqrt{-1}$ to the coordinates with
$a\mid i$ and zero to the others, for every $1\le a\le k$.
These translation vectors form a basis by triangularity. Their
integer lattice is Zariski dense, as follows by univariate polynomial
uniqueness one coordinate at a time.

The Wronskian of all subset products is therefore nonzero (a basis
of analytic germs can be put into distinct leading orders by constant
changes of basis, yielding a nonzero Vandermonde leading term). Write
$E=\prod_{i=1}^k(1-Y^i)$. On multiplying the derivative row of
order $a$ by $E^a$, its entries are polynomials in the $g_i$
with coefficient degrees in $Y$ at most $ae$, by the product rule
and $\deg(Eg_i')<e$. The determinant after these row scalings is
unchanged if arbitrary constants are added to the $g_i$, as this
acts on the columns by a triangular matrix of determinant 1.
Equivalently this is an identity with formal variables for the
undifferentiated $g_i$, and we can set them to zero. Thus the
scaled determinant is a nonzero polynomial of degree at most
$em(m-1)/2$. Since $E(0)=1$, no nonzero constant combination
of the subset products can vanish to order greater than
$em(m-1)/2+m-1$. Indeed, replace a column having nonzero coefficient by
that combination and expand along the column. Truncation to
$f_{j_*}$ preserves every Taylor coefficient through this bound.
This proves (4).

Consequently, a nonzero linear combination $P$ of the $s^k$ monomials
$\prod_{i=1}^k X_{i,b_i}$, $1\le b_i\le s$, remains nonzero
after substituting $X_{i,b}=j_*! f_{j_*}(Y_b^i)$. Indeed the
monomials yield different tensor products of (4) in independent
variables, up to a common nonzero scalar. The resulting degree in
each variable is at most $H$. If $P$ has rational coefficients
then even the specialization $Y_b=Z^{t_b}$ is nonzero. By (3)
the exponents of distinct monomials are distinct modulo $q$.
Their powers of $Z$ are independent over $\mathbb Q$ since
$1,Z,\ldots,Z^{q-1}$ form a basis over $\mathbb Q(Z^q)$.

## 4. Interpolation for the whole depth

Take $s=\min(\ell-2,S)$. For bounded $s$, (1) follows on
increasing the absolute constant from
$\log R_n\le N\log(L(1+\sum_{b\le n}1/b))=O(n^2)$.
We prove the remaining assertion for all sufficiently large $s$.
Write
$$
 r_0=\lfloor(1-2/s)k\rfloor,\qquad
 B_{j,i,b}=j! f_j(Y_b^i).
$$
Choose a nonzero integer block polynomial $P$ of the form in §3
such that at $B_j$, $1\le j\le s$, all derivatives of orders
$<r_0$ in the variables $X_{i,b}$ with $b<s$ vanish identically
as polynomials in the $Y_b$, including the derivative of order zero.
The number of scalar linear conditions is at most
$$
 s(se+1)^s\sum_{a<r_0}\binom{k}{a}(s-1)^a
 \le s(se+1)^s s^k \exp(-k/(3s))<s^k/2.
$$
The middle estimate is the binomial upper tail for at least twice
the mean $k/s$ successes of probability $1/s$ (or apply Markov
to $2^T$ for the success count $T$). The last bound uses the choice
of $k$. Each derivative chooses distinct blocks and one of the
$s-1$ variables in each, with degree in each $Y_b$ at most $se$ after
substitution. The matrix entries are at most $B=(s\,s!)^k$ in
absolute value by the coefficient sum. For $M=s^k$ unknowns,
the integer box $[0,4MB]^M$ has more points than the number
$(8M^2B^2+1)^{M/2}$ bounding its possible images. Taking a
difference gives $\log\|P\|_1=O(ks\log s)$.

Let
$$
 G=\sum_{b=1}^s(\sigma_{t_b}a),\qquad
 \theta=P\big((\sigma_i\sigma_{t_b}a)_{i,b}\big)\in O.
$$
All $i\le k$ are units modulo $n$. At a prime
$n/(j+1)<p\le n/j$, for $j\le j_*$, we have $p>\sqrt n\ge q$ and
$$
 \sigma_i\sigma_{t_b}a\equiv
 \frac{L}{p\,j!}\sigma_p\big(B_{j,i,b}((Z^{t_v})_v)\big)\pmod{pO}.
                                                                    \tag{5}
$$
Indeed only indices divisible by $p$ survive and $p^2>n$.
The common scalar is a unit at $p$.

Here $\theta\ne0$. Otherwise (5) implies that the nonzero algebraic
integer $C=P(B_{j_*}((Z^{t_v})_v))$ from §3 belongs to $pO$ at
every prime in the band $j_*$, by applying $\sigma_p^{-1}$.
Every conjugate of $C$ has logarithmic absolute value bounded
above by $\log\|P\|_1+k\log(j_*\,j_*!)=\exp(O(k))$.
But $C$ would be divisible by the product of these primes in $O$.
By §3 their logarithmic sum is $\gg n/J^2=n^{1-o(1)}$, whereas
$\exp(O(k))=n^{o(1)}$. This contradicts the bound on the norm.

In each band $1\le j\le s$, discard primes with
$\operatorname{ord}_n p\le j$. Over the whole range this discards
at most $\sum_{a=1}^s a$ primes since the unit group modulo $n$ is
cyclic and each residue occurs at most once. At a retained prime
the entries in (5) are units at every place over $p$, since a
primitive $n$-th root in characteristic $p$ has degree greater
than $j$ and $f_j$ is nonzero of degree $j$.
Divide each block by its last entry. Multilinearity shows that
the derivatives specified above vanish also in the ratios at the
comparison array because normalization divides each derivative by
the product of the reference entries in the undifferentiated blocks. The actual
ratios differ from the translated comparison ratios by multiples
of $p$ locally. The exact multilinear expansion therefore gives
$\theta\in p^{r_0}O$. All monomials also belong to
$\prod_{i=1}^k\sigma_i G$, coprime to every retained band prime.

Let $M_0$ be the product of all retained primes. Then
$\log L-\log M_0=O(n/s)$ since the loss consists of primes at most
$n/(s+1)$, higher powers and the discarded primes. Taking norms
of $(\theta)\subseteq M_0^{r_0}\prod_i\sigma_i G$ gives
$$
 \frac{\log\mathcal N G}{N}
 \le \log L+\log(1+\textstyle\sum_{b\le n}1/b)
       +\frac{\log\|P\|_1}{k}-\frac{r_0}{k}\log M_0
 \ll n/s.
$$
At every prime $p\ne q$ with $\ell\mid\operatorname{ord}_q p$,
the decomposition group contains the order-$\ell$ subgroup.
All $s$ conjugates have identical depths at every place above
that prime. The ideal sum $G$ thus retains those depths in full.
This proves (1).

## 5. Keeping a fixed proportion without a bounded factor count

We give the filter estimate in enough detail to track the dependence
on its size. For $z\ge3$ let
$$
 b_z=\#\{\ell\mid q-1:\ell\text{ odd prime},\ \ell\le z\},\quad
 B_z=2^{b_z},\quad
 D_z=\sum_{\ell\mid q-1,\ \ell>z,\ \ell\text{ prime}}
                     \frac1{\min(\ell,S)}.
$$
There are absolute constants $c_0,C_0>0$ such that for all
sufficiently large $q$ and all $z\ge3$,
$$
 F(q):=\inf_{\nu\ge1}\frac{\log U(q,\nu)}{q^{4\nu}}
 \ge \frac{c_0}{B_z}-C_0 D_z.                                    \tag{6}
$$

In the cyclic unit group take elements $u_\ell$ of order $\ell$
for each of the $b_z$ primes and for $2,q$. Write
$$
 \Delta=\prod_\ell(1-\sigma_{u_\ell}),\qquad
 \beta=a^\Delta,\qquad \gamma=\prod_\ell(1-u_\ell)\pmod n .
$$
We always include the order-$q$ subgroup, taking $u=u_q=1+n/q$.
The resulting difference annihilates the depth vector over each prime
whose decomposition group has order divisible by $q$.
The remaining factors $1-u_\ell$ are units modulo $q$, so
$q^{2\nu-1}\mid\gamma$ but $q^{2\nu}\nmid\gamma$.
The factor at 2 makes every complex absolute value of $\beta$ equal
to one. Its depth vector vanishes at $q$ and at primes whose
decomposition group contains any of the chosen elements.
All remaining primes either split completely or have order modulo
$q$ divisible by a prime counted in $D_z$. At each rational
prime the factor at 2 leaves the negative part of the depth vector
with weighted mass exactly $v_p(E_n)\log p$ (each depth is
weighted by its residue degree times $\log p$). A further difference
of translates at most doubles this mass by the triangle inequality,
since positive and negative masses coincide. The denominator ideal
$I$ of $\beta$ therefore satisfies
$$
 \log\mathcal N I\le
 2B_z\left(\log((E_n)_*)+C_0 n^2D_z\right)
$$
by (1).

At first-band primes $n/2<p<n$, we have
$\beta\equiv Z^{\gamma p}\bmod pO_{(p)}$, using (5) at $j=1$
and the zero augmentation of the filter. This is a nontrivial
$q$-th root. Also $\beta\equiv1\bmod qO_{(q)}$, so it is not
torsion. Indeed the only root of unity in $K$ congruent to 1
modulo $qO_{(q)}$ is 1, since a nontrivial $q$-power root
$\xi$ satisfies $v_q(1-\xi)\le1/(q-1)$ and negatives reduce
to $-1$ at the ramified place.

Let $\beta'$ use $u^2$ in place of $u$ in the filter. It has
the same upper bound on its denominator ideal $I'$ since $u^2$
still has order $q$, and $\beta'=\beta\,\sigma_u\beta$.
The difference
$$
 \eta=\beta'-\sigma_{1+u}\beta
$$
vanishes at every first-band prime by the displayed reduction,
as $1+u$ is a unit modulo $n$. But $\eta\ne0$. Otherwise
$1+\sigma_u-\sigma_{1+u}$ annihilates the divisor of $\beta$.
On the complex vector space spanned by the finite union of the
orbits of its prime divisors, the group acts through commuting
finite-order operators, hence diagonalizes simultaneously. A zero
eigenvalue would give $|1+\chi(u)|=1$ for a character $\chi$,
forcing $\chi(u)$ to be a primitive cube root. This is impossible
for $q\ge5$. Consequently $\beta$ would be a unit with all absolute
conjugates one, hence torsion by Kronecker's theorem, a contradiction.

All complex absolute values of $\eta$ are at most 2. Clearing with
$I'\sigma_{1+u} I$, coprime to every first-band prime, gives
$$
 4B_z\big(\log((E_n)_*)+C_0 n^2 D_z\big)
 \ge\log\mathcal N I'+\log\mathcal N I
 \ge N\left(\sum_{n/2<p<n}\log p-\log2\right).
$$
Uniformly in $\nu$ the last expression is $(1/2+o(1))n^2$ by the
prime number theorem. Moreover
$$
 \log V\le \sum_{1<d\mid n/q}\varphi(d)
       \log\left(L\left(1+\sum_{j\le n}1/j\right)\right)=O(n^2/q),
$$
since the sum of the totients over these divisors is $n/q-1$.
As $B_z\le 2^{\omega(q-1)}=q^{o(1)}$ by the factorial bound, this
overlap is $o(n^2/B_z)$ uniformly. Taking the infimum gives (6)
for any fixed $0<c_0<1/8$, for instance $c_0=1/9$.
In particular with all primes selected $F(q)^{-1}\ll2^{\omega(q-1)}$.

### A pointwise bound with no unknown cutoff in the residual range

Write $B=2^{\omega(q-1)-1}$ and take all primes in the filter.
If $n=q^{2\nu}\ge10^{12}$ and $q-1\ge13 B$, then
$$
                         \log U\ge\frac{n^2}{200B}.                  \tag{8}
$$
In particular the hypotheses hold for every residual prime root and
every residual prime-power root with base $q\ge47$. Indeed, if
$B\le2$ the ratio $(q-1)/B$ is then at least 23. For $B=4$
one has $q\ge53$ since $47-1$ has only one odd prime divisor.
For $B\ge8$, the ratio is at least $2\cdot3\cdot5\cdot7/8$.
The residual root cutoff gives $n\ge1\,284\,239^2>10^{12}$.

Here are elementary estimates to make the constants explicit. Put
$\psi(x)=\sum_{p^j\le x,\ j\ge1}\log p$, $H(x)=\log(\lfloor x\rfloor!)$
and
$$
 T(x)=H(x)-H(x/2)-H(x/3)-H(x/5)+H(x/30).
$$
In the prime-power expansion of $T(x)$ the weight at $p^j$ is
$w(\lfloor x/p^j\rfloor)$, where
$w(b)=b-\lfloor b/2\rfloor-\lfloor b/3\rfloor-\lfloor b/5\rfloor+\lfloor b/30\rfloor$.
By reducing modulo 30 it equals one on
$1,2,3,4,5,7,8,9,11,13,14,17,19,23,29$ and zero elsewhere.
Thus $\psi(x)-\psi(x/6)\le T(x)\le\psi(x)$.
For $x\ge1$, integration of $\log t$ gives
$H(x)=x\log x-x+O_1(1+2\log x)$, where $O_1$ denotes absolute
error at most its argument. For $0<x<1$ the error is at most 1.
Hence
$$
 |T(x)-cx|\le5(1+2\log x)\quad(x\ge1),\qquad
 c=\frac{\log2}2+\frac{\log3}3+\frac{\log5}5-\frac{\log30}{30}
 \in(0.9212,0.9214).
$$
For example the last interval follows by summing the first 16 terms
of $2\sum_{j\ge0}t^{2j+1}/(2j+1)$ for $\log a$, $t=(a-1)/(a+1)$,
$a=2,3,5$, and bounding the tails by geometric series.
Summing the upper estimate at $x,x/6,\ldots$ down to 1 gives
$$
 cx-5(1+2\log x)\le\psi(x)
 \le(6c/5)x+5(1+2\log x)(1+\log x/\log6).
$$
Since $\psi(n)-\vartheta(n)\le\sqrt n\log n$, these estimates give
$$
 \vartheta(n)-\vartheta(n/2)-\log2\ge0.367n,\qquad
 \log\left(L\left(1+\sum_{j\le n}1/j\right)\right)\le1.106n.
$$
Indeed the errors from the displayed bounds on $\psi$ at $n,n/2$,
together with $\sqrt n\log n$, $\log 2$ and $\log(2+\log n)$,
sum to less than $0.0001n$ at $10^{12}$ and decrease relative to
$n$ thereafter. Here $\vartheta(x)=\sum_{p\le x}\log p$.

When all primes are selected the denominator estimate uses no
remainder term and does not require (1). Subtracting $\log V$ from
the resulting bound gives
$$
 \frac{B\log U}{n^2}
 \ge \left(1-\frac1q\right)
       \left(\frac{0.367}4-\frac{1.106 B}{q-1}\right)
 \ge \frac{13}{14}\left(\frac{0.367}4-\frac{1.106}{13}\right)
 >\frac1{200}.
$$
This is a lower bound for the logarithm counting all multiplicities.

### The finite statements checked in Lean

[SplitOrderFilter.lean](../../Yamamura/Research/SplitOrderFilter.lean)
works on functions on an arbitrary finite abelian group.
For each rational prime $p\ne q$ choose one place $P$ above it.
Use the row $d_p(x)=v_P(\sigma_x a)\log p$ on $(\mathbb Z/n)^\times$.
Each place occurs with multiplicity its residue degree, so the absolute
sum of the row is $v_p(R_n)\log p$. It suffices to use primes dividing
$R_n$. Let $v_p(x)=d_p(x)-d_p(-x)$ here denote a signed row.
Its absolute sum is $2v_p(E_n)\log p$ (on the right $v_p$ denotes
integer valuation). Its majorant in the sense of absolute sums can
be taken to be $w_p=2d_p$ by the triangle inequality.

* `vanish` and `mass_le` prove the stabilizer and variation estimates
  for a list of differences. In `truncate` take the list to contain
  $u_q$ and the $b_z$ small odd-order generators. Use the signed rows
  just defined. For each omitted $\ell$ use the set of $t_b$ in §4
  (or the singleton $\{1\}$ for bounded $\ell$). A nonsplit prime
  either fixes the signed row under a listed generator or fixes $w_p$
  under every translate in one such set. The absolute minima defining
  `common`, summed over $p$, equal twice the log norm of the corresponding
  ideal $G$. Thus the proof of (1), including its bound on $G$, supplies
  precisely the tail bound required here. Half the absolute sum of
  the filtered rows is $\log\mathcal N I$ by the factor at 2.
* `period_three` and `trivial_kernel` replace the diagonalization above.
  If $v(tx)=v(x)+v(ux)$, expand the sum of
  $(v(x)+v(ux)+v(u^2x))^2$ over the group. Reindexing makes it zero,
  so $v(u^3x)=v(x)$. If $u^q=1$ and $3\nmid q$ then $v(ux)=v(x)$,
  and $v(tx)=2v(x)$ forces $v=0$. Use $t=1+u$ in the residue ring
  and take the rows of the divisor of $\beta$.

The assignment of the arithmetic rows, estimates for ideals, and all
asymptotic and numerical conclusions here remain paper arguments.

## 6. Inverse moments

Write $Z_0=(\log X)^{1/16}$ and take $3\le z\le Z_0$. For
every fixed positive integer $h$ we claim
$$
 \mathbb E_X B_z^h\ll_h(\log(2z))^{O_h(1)},\qquad
 \mathbb E_X D_z^h\ll_h z^{-h}.                                 \tag{7}
$$
We use the [Brun–Titchmarsh inequality, (1.2)](https://arxiv.org/pdf/2404.01003)
and the prime number theorem, so for every $d\le\sqrt X$,
$\mathbb P_X(d\mid q-1)\ll1/\varphi(d)$. Expanding
$B_z^h=\prod_{2<\ell\le z}(1+(2^h-1)\mathbf1_{\ell\mid q-1})$
over primes gives only moduli at most
$\exp(O(Z_0))<\sqrt X$. Hence its expectation is bounded by a
constant times $\prod_{2<\ell\le z}(1+(2^h-1)/(\ell-1))$,
which gives the first claim by the prime reciprocal sum.

In $D_z$, primes above $Y=X^{1/(2h)}$ contribute
$O_h(1/S(X))$ deterministically, taking
$S(X)=\lfloor(\log X)^{1/8}\rfloor$.
Expand the $h$-th power of the remaining sum and group equal
primes. Every product of distinct selected primes is at most
$Y^h=\sqrt X$, so the expectation for each multiplicity pattern
is bounded by a constant times a product with one factor for each
multiplicity $a$. Each factor satisfies
$$
 \sum_{z<\ell\le Y}\frac{\min(\ell,S(X))^{-a}}{\ell-1}
 \ll_a z^{-a}+\frac{\log\log X}{S(X)^a}
 \ll_a z^{-a}
$$
over primes. Multiplicities sum to $h$, proving (7).

If $B_z\le\sqrt z$ and $D_z\le c_0/(2C_0\sqrt z)$, then (6)
gives $F\ge c_0/(2\sqrt z)$. Consequently for every fixed
$A>0$, using (7) with $h$ sufficiently large,
$$
 \mathbb P_X(F^{-1}>2\sqrt z/c_0)\ll_A z^{-A}
 \qquad(3\le z\le Z_0).
$$
This bounds the contribution of $F^{-1}\le2\sqrt{Z_0}/c_0$
to (2) by summing a geometric series over dyadic $z$.
For the rest, the bound after (6) gives
$\mathbb E_X F^{-2r}\ll_r (\log X)^{O_r(1)}$. Indeed for
$b=2^{2r}$ sum $b^{\omega(m)}=\sum_{d\mid m,\ d\text{ squarefree}}(b-1)^{\omega(d)}$ over **all** $m\le 2X$, using the Euler
product bound $\prod_{p\le2X}(1+(b-1)/p)$ and dividing by the
number of primes in the interval. Cauchy–Schwarz and the tail bound
at $Z_0$, taking $A$ large in terms of $r$, now prove (2).

The first unresolved question is whether all the depth remaining in
$U$ can be supplied by repeated or paired places when the rational
product is square. Neither theorem asserts a lower bound for the
squarefree part, even on a density-one set.

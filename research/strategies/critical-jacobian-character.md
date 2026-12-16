# A single character and its transfer to good primes

This paper argument for #870 and #871 refines the [Jacobian rank criterion](critical-jacobian-rank.md). Fix **one** third-quarter odd square $n=m^2$ as there. Use $h=M/2$, $G(Z)=1+\cdots+Z^{n-1}$, $\alpha_\zeta=M H_n(\zeta)$ and $B(X)=\prod_{\zeta\ne1}(X-\alpha_\zeta)$ for $\zeta\in\mu_n$. Write $C:Y^2=B(X)$ and $J=\operatorname{Jac}(C)$. The divisor evaluation $U$ and its logarithm $\lambda$ are defined in §2 of that note. No bound on the rank is needed for these formulas.

## 1. One bit

For $V\in J(\mathbb Q)$ define
$$
 \psi(V)=\sum_{x\in\mu_n\setminus\{1\}}(x^{-1}+x^{-4})\,\lambda(V)_x,
 \qquad x=\overline{\zeta^h}
$$
in the dyadic residue field. This is independent of constants added to the vector, since both powers permute $\mu_n$. It lies in $\mathbb F_2$ by Frobenius equivariance of the evaluations of a rational divisor. It is a homomorphism vanishing on $2J(\mathbb Q)$ and on $D=[\infty_- -\infty_+]$.

It also kills all torsion. To see this on a two-torsion vector $w$, interpolate its coordinates by $W$ with arbitrary value at 1. Then $\psi$ is the sum of coefficients 3, 4 and 5 of $Z(Z+1)W$ reduced modulo $Z^n-1$, by root orthogonality. Indeed $x(x+1)(x^{-3}+x^{-4}+x^{-5})=x^{-1}+x^{-4}$ in characteristic two. By (5) of the companion proof,
$$
 Z(Z+1)W\equiv (1+Z+Z^2)P+c(Z^2+Z)\pmod{Z^n-1}
$$
for an even-power polynomial $P$ of degree at most $n-1$, with $P(1)=0$. The high terms of degrees $n,n+1$ cannot contribute to the three selected coefficients, whose sum is $p_2+(p_2+p_4)+p_4=0$. Use the absence of rational four-torsion proved in the companion note, and that odd torsion is killed.

On the other hand for any rational point $P_0$ with $X(P_0)\in4\mathbb Z_2$, (3) there gives
$$
 \psi([P_0-\infty_+])=\sum_{x\ne1}(x^{-1}+x^{-4})(x+x^{-1})=1.
$$
Indeed adding the term at $1$ costs nothing, and only the constant monomial has nonzero sum over $\mu_n$. In particular, **$\psi(J(\mathbb Q))=0$ suffices for the desired nonsquareness**, even at rank greater than one. A proof of that vanishing for all residual degrees is missing.

## 2. Odd places

Put $\mathcal A=\mathbb Q[Z]/G(Z)=\prod_{1<d\mid n}\mathbb Q(\zeta_d)$ and let
$$
 \gamma_\zeta=1+2a\zeta^{-h},\qquad
 \beta_\zeta=\gamma_\zeta/\gamma_{\zeta^4}
$$
for any odd integer $a$. The norms of $\beta$ on every conductor are one. For any place $v$ of $\mathbb Q$ write
$$
 \mathcal H_v(U,\beta)=\prod_{w\mid v}(U_w,\beta_w)_w
$$
for the quadratic Hilbert symbols on the field factors of $\mathcal A\otimes\mathbb Q_v$. A common scalar on $U$ has no effect. Indeed the automorphism $\zeta\mapsto\zeta^4$ permutes the places, and scalar contributions from numerator and denominator cancel. The same argument works on any union of orbits of this permutation of places.

Then
$$
              (-1)^{\psi(V)}=\prod_{p\ {\rm odd}}\mathcal H_p(U(V),\beta).
                                                                    \tag{1}
$$
Use [Milne, *Class Field Theory*, III, Theorem 4.4 and Remark 4.8](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=122) for the properties and product formula. Archimedean factors are complex. At 2 all factors are unramified and $\zeta\mapsto\zeta^4$ preserves each place by acting as Frobenius squared. In particular $(2,\beta)_w=1$ even separately at each dyadic place. The unit logarithm of $\beta$ is $x^{-1}+x^{-4}$. The formula for units $u,v$ in a finite unramified dyadic field is
$$
 (u,v)=(-1)^{\operatorname{Tr}_{k/\mathbb F_2}(\ell(u)\ell(v))}.
$$
Taking traces sums the products over the Frobenius orbits of the labels. This proves (1).

Here is a verification of the dyadic formula. Divide by the Teichmüller factors, which are squares, to write the units as $1+2A,1+2B$. If $A$ is a unit, adjoining $\pi=1+\sqrt{1+2A}$ gives an Eisenstein uniformizer, with basis $1,\pi$ for the integers. A norm of residue one from a unit $c+d\pi$ has $c\equiv1\bmod 2$ and is $c^2+2cd-2Ad^2$. Thus $B\equiv d-Ad^2\bmod2$ is necessary and sufficient. Sufficiency follows by fixing $c=1$ and using Hensel's lemma on the equation in $d$ with odd derivative. The residue equation is solvable exactly when $\operatorname{Tr}(\bar A\bar B)=0$, by the image of $z\mapsto z+z^2$. If $A$ is divisible by 2, the extension is split or unramified by the polynomial of $(\sqrt{1+2A}-1)/2$, whose reduction is separable. All units are then norms.

## 3. A uniform transfer, with an arbitrary cutoff

Let $S$ be any finite set of odd primes containing every odd prime at most $n$ and every odd prime dividing the numerator of $\operatorname{disc}B$. Thus outside $S\cup\{2\}$ the monic $B$ is integral with separable reduction. Additional primes may be put in $S$ freely. Take $a>0$ odd divisible by every prime of $S$ and put
$$
 z=-2a,\qquad N=G(z)>0.
$$
All $p\mid N$ lie outside $S$ since $G(0)=1$. The following formula holds for **every** $V\in J(\mathbb Q)$ for this single choice of $a$.

For $p\mid N$ take the two rational branch places given by the labels reducing to $z^s,z^{s'}$ modulo $p$, where $s,s'$ are inverses of $h,4h$ modulo $n$. Lift the labels to $\mu_n$ by Hensel's lemma. Write $u_{p,1},u_{p,2}$ for the corresponding evaluations of $U(V)$ in $\mathbb Q_p$. The places may coincide, in which case the ratio is one. For a nonzero $u\in\mathbb Q_p$ write $\operatorname{ac}_p(u)$ for the residue of $u p^{-v_p(u)}$. Then
$$
 (-1)^{\psi(V)}
 = \prod_{p\mid N}
   \left(\frac{\operatorname{ac}_p(u_{p,1}/u_{p,2})}{p}\right)^{v_p(N)}. \tag{2}
$$
In particular the same character is available on arbitrarily distant, pairwise disjoint finite sets of good primes, by adding earlier primes to $S$.

**Proof.** At $p\in S$, $\beta$ is one modulo $p$ and hence square. For $p\notin S$ odd, every component of $U(V)$ has even valuation after removing a common scalar. In fact for a rational degree-zero divisor representing $V$, divide the vector by the product of $X(Q)$ over its finite points with negative $p$-adic valuation of $X(Q)$, using their multiplicities. This is a $\mathbb Q_p$ scalar by local Galois invariance. The normalized factors there are units. At finite integral points only one branch difference can be nonunit, and then its valuation is even by the curve equation. At a branch point itself the prescribed leading coefficient is a unit by separability. More explicitly, over each local field factor of $\mathcal A$ group the geometric points into orbits. At an integral nonbranch point close to its distinguished label, the valuation of that difference in the point's own field is even since all the other differences have valuation zero. Taking the orbit norm multiplies that integer valuation by the residue degree and preserves evenness.

The norm of $\gamma$ is $G(-2a)$ by permuting the labels. For $p\mid N$, $z$ has order dividing $n$ and different from one modulo $p$ since $p\nmid n$. Exactly one branch label has nonunit $\gamma$, namely the lift of $z^s$. It belongs to a degree-one place, and $v_p(\gamma)=v_p(N)$ there. The denominator has the analogous valuation at the lift of $z^{s'}$. The odd-local Hilbert formula now gives (2). Indeed after removing the common scalar and squares in the first variable, a unit $u$ pairs with a second variable of valuation $j$ by $\left(\frac{\bar u}{k}\right)^j$, the quadratic character in the residue field to power $j$. This follows also from the norm criterion, since a nonsquare unit gives the unramified quadratic extension. All remaining local factors are one. This completes the proof.

## 4. A sign forced without assuming a rational point

Write $A(Z)=L_n(1+H_n(Z))$ with $L_n=\operatorname{lcm}(1,\ldots,n)$ and $R=\prod_{\zeta\ne1}A(\zeta)$. Enlarge $S$ to contain also every odd prime divisor of $R$. With the preceding choices one has
$$
             \left(\frac{A(z^s)A(z^{s'})}{N}\right)=-1                 \tag{3}
$$
as a Jacobi symbol. In particular an auxiliary prime above any given cutoff has *opposite* quadratic signs at the two displayed labels. For this assertion $S$ may omit the divisors of $\operatorname{disc}B$ above $n$ that do not divide $R$.

To prove it, apply the same Hilbert product calculation directly to the vector $(-M-\alpha_\zeta)_\zeta$. At 2 its logarithm is still (3) of the companion note up to a constant, regardless of any square root of $B(-M)$. At odd places above $p\notin S$ the entries are units as $p>n$ and $p\nmid R$. In the two selected components their ratio reduces to $A(z^s)/A(z^{s'})$, and an inverse has the same quadratic character. This yields (3) unconditionally.

In contrast to the full resultant test in [#244](https://github.com/porarrirr/yamamura-conjecture/pull/244), this forced sign compares **two branch values only**. More branch values can compensate for it. In particular computing (3) again gives no contradiction to a square discriminant. To use (2) one must constrain the simultaneous image of rational divisor classes, or control the other labels in a full product. The [fixed dyadic probe obstruction in #698](https://github.com/porarrirr/yamamura-conjecture/pull/698) is another reason to keep the rational-point and local-sign assertions separate.

## 5. Forcing a contrast in every conductor above three

In fact fix $a$ divisible by the odd primes up to $n$ and those dividing $R$, and as before any additional cutoff primes. For each $d>1$ dividing $n$ put $N_d=\Phi_d(-2a)$, and for $k\in(\mathbb Z/d)^\times$ let $s_k=(hk)^{-1}\bmod d$. Define the integer Ramanujan sum $c_d(j)=\sum_{x\ {\rm primitive}\ d} x^j$ in characteristic zero and put $\delta=(L_n/M-1)/2$. Then **each** single-label Jacobi symbol is given by
$$
        \left(\frac{A(z^{s_k})}{N_d}\right)
     = (-1)^{c_d(k-1)+c_d(k+1)+\delta\mu(d)}.                          \tag{4}
$$
All $N_d$ are positive odd integers. Work in $\mathbb Q(\zeta_d)$ alone, and apply Hilbert reciprocity to $A(\zeta_d)$ and $1+2a\zeta_d^{-hk}$. There is no scalar quotient in this calculation. The first input is a dyadic unit with logarithm $x+x^{-1}+\bar\delta$ by (1) of the companion note, since $M\ge 8$ and $L_n/M$ is odd. The second has logarithm $x^{-k}$. Their trace pairing summed over the dyadic places gives the exponent on the right of (4), since $c_d(k)=\mu(d)$. At odd primes the same single-label computation as in §3 applies, now with the numerator alone and the norm $N_d$.

For every $d>3$ the right side takes **both** signs. To see it, let $D=d/\operatorname{rad}(d)$. Geometric summation and Möbius inversion give $c_d(j)=\sum_{b\mid(d,j)}b\mu(d/b)$. Since $d$ is odd this is odd exactly when $\gcd(d,j)=D$. Indeed in each prime-power factor the two possible nonzero terms cancel modulo 2 when the entire prime power divides $j$, and exactly one contributes when the valuation is one below its exponent.

* If $D>1$, at $k=1$ the two Ramanujan sums are both even. Choose $k$ with $\gcd(d,k-1)=D$ and $k$ a unit, by taking $k\equiv1+\ell^{e-1}\bmod\ell^e$ at each $\ell^e\parallel d$. As $D$ is odd and greater than one it cannot divide $k+1$, so exactly one sum is odd.
* If $D=1$, precisely one sum is odd at $k=1$. For prime $d>3$ take $k=2$ to make both odd. For composite squarefree $d$, take $k$ congruent to 1 at one prime factor and $-1$ at all others to make both even.

Consequently, **simultaneously for each $d\mid n$, $d>3$, a different prime $p>n$ exists at which two actual order-$d$ labels have opposite signs**. Indeed some $p\mid N_d$ of odd valuation distinguishes the chosen pair. It satisfies $\operatorname{ord}_p(z)=d$, hence $p\equiv1\bmod d$, and cannot occur for any other $d$. The cutoff can be made arbitrarily large. This is information within a conductor, not about the parity of the number of negative labels over all conductors.

## Controls

Run `python3 Yamamura/Research/check_critical_character.py` with Python 3.12.16, standard library only. At $n=25,49$ it computes $R$ by a fraction-free determinant in $\mathbb Z[Z]/G$, takes $a=R L_n/M$, and checks (3) with $N$ of bit lengths 20,665 and 167,618. The two symbols are $(-1,1)$ and $(1,-1)$ respectively. The test uses no factorization of the auxiliary moduli.
It also verifies (4) at $d=q$ for $k=1,2$ and at $d=q^2$ for $k=1,q+1$, for both $q=5$ and $7$. The symbol pairs are respectively $(-1,1),(1,-1)$ for $q=5$ and $(1,-1),(1,-1)$ for $q=7$.

## 6. All conductors at one split prime

There is a stronger simultaneous statement if we allow Chebotarev in place of the explicit Jacobi modulus. The characters here use $F_n$ itself, so there is no $L_n/M$ correction. The prime can be taken **the same for every conductor at once**.

For $d\mid n$, $d>1$, write $k(d)=\#\{p:p^2\mid d,\ p\text{ prime}\}$. There is a positive-density set of rational primes $l\equiv1\bmod n$, $l\equiv7\bmod8$, such that:

* all nontrivial $n$th roots are units of evaluation, meaning $F_n(y)\ne0\bmod l$ at each such root;
* the signs at $y$ and $y^{-1}$ are equal;
* for **each** $d>1$ dividing $n$, exactly $2^{1+k(d)}$ order-$d$ roots have negative sign.

In particular one sees both signs for every $d>3$, since $\varphi(d)>2^{1+k(d)}$ there. Every whole conductor has **positive** sign on these rows. These primes therefore give an actual simultaneous cancellation at good primes. No assertion about odd valuations at primes dividing the product follows.

### The dyadic linear space

Put $K=\mathbb Q(\zeta_n)$, $x=\overline{\zeta_n^h}$, and
$B_2=\mathcal O_K/2=\mathbb F_2[X]/\Phi_n(X)$, with $X$ mapping to $x$. Here $h=M/2$ is a unit modulo $n$, and $B_2$ is a product of finite fields. Apply the logarithm in §2 of the rank note simultaneously to all places above 2, including division by the local power of 2. It gives an additive map on squareclasses
$$
 \ell:K^\times/K^{\times2}\longrightarrow B_2,\qquad
 \ell(F_n(\zeta_n^i))=x^i+x^{-i},\quad \ell(-1)=1,\quad\ell(2)=0.
$$
Indeed $M F_n(\zeta_n^i)$ has the same reduction modulo 4 as $\alpha_{\zeta_n^i}$ and $\ell(M)=0$. The argument even works simultaneously for any fixed finite list of integral constant shifts instead of 1, excluding finitely many primes.

For a linear functional $\lambda:B_2\to\mathbb F_2$ put $f(i)=\lambda(x^i)$ on $\mathbb Z/n$. Such functions are **exactly** those satisfying
$$
 \sum_{j=0}^{p-1}f(i+jn/p)=0\qquad(p\mid n,\ p\text{ prime},\ i\bmod n). \tag{5}
$$
Necessity follows by geometric summation. For sufficiency, use CRT coordinates modulo $p^a\parallel n$. On each coordinate line the value at one chosen lift of each residue modulo $p^{a-1}$ is the sum of the other $p-1$ values. By induction on the number of omitted coordinates this leaves at most $\prod_{p^a\parallel n} (p-1)p^{a-1}=\varphi(n)$ free values. The functions coming from the dual of $B_2$ already have that dimension since powers span.

The space of resulting sign rows
$$
                      s_i=f(i)+f(-i)\quad (i\ne0)                     \tag{6}
$$
has dimension $\varphi(n)/2$. Indeed the matrix transposed to this map has image the span of $x^i+x^{-i}$, which is the image of $1+\iota$ on $B_2$, where $\iota(x)=x^{-1}$. Over an algebraic closure the involution permutes the primitive roots in distinct pairs, giving the claimed rank also over $\mathbb F_2$. Thus the actual $F_n(\zeta_n^i)$ have squareclass rank at least $\varphi(n)/2$ in $K$. This refers to the individual values, not their rational norms.

### Realization and sparse rows

Every row (6) occurs at a positive-density set of split primes with a suitable choice of primitive root in the residue field. Adjoin to $K$ the square roots of all the indicated values together with $\sqrt{-1}$ and $\sqrt 2$. This finite extension is Galois over $\mathbb Q$, since conjugation permutes the radicands. Over $K$ a sign assignment on the square roots occurs if it respects every squareclass relation. Indeed the orthogonal complement of the sign image consists of the products of roots fixed by that Galois group, exactly the products with square radicand in $K$. The assignment from $\lambda\circ\ell$ respects these relations. Apply [Chebotarev, Milne ANT, Theorem 8.31](https://www.jmilne.org/math/CourseNotes/ANT210.pdf#page=129) over $\mathbb Q$ to the conjugacy class of the resulting automorphism. Choose a place with that Frobenius element. It fixes $K$, so the underlying prime splits in $K$. Outside finitely many primes the Frobenius signs are precisely the Legendre symbols after reduction. If $f(0)=1$ then $-1$ is a nonsquare and 2 is a square, so $l\equiv7\bmod8$.

Take $f$ to be the indicator of a Cartesian product of the following local supports modulo $p^a$:
$$
 \{0,p^{a-1}\}\ \cup\
 \bigcup_{j=0}^{a-2}\{p^j,p^j+p^{a-1}\}.
$$
Every fibre modulo $p^{a-1}$ meets this support in zero or two elements, proving (5). Each support meets its negative only at zero, since $p$ is odd. It has one element each of additive orders 1 and $p$, and two elements of every order $p^b$ for $2\le b\le a$. Thus $f(0)=1$, and (6) has exactly the claimed counts.

These are the minimum *nonzero* counts separately at each order within the row space (6). For $k(d)>0$ start at any nonzero entry of order $d$ and vary the $k(d)$ top digits corresponding to $p^2\mid d$. All entries in the resulting box still have order $d$. The lines in each direction have even weight by (5), so the box has weight at least $2^{k(d)}$ by induction, using two nonempty parallel slices at each step. The negative box is disjoint because the residue of any such coordinate modulo $p^{a-1}$ is nonzero, and has the same weight. For $k(d)=0$ simply use the distinct inverse pair. This minimum does not apply to arbitrary rows outside the dyadic space.

Run `python3 Yamamura/Research/check_critical_simultaneous.py` with Python 3.12.16 and the standard library. It checks (5), (6), exact binary ranks $10,21,126,1026$ and the counts at $n=25,49,441,3249$. At $n=25$ the script also verifies primality of $236265751$, the exact order of $82083340$ and the evaluations at all its nontrivial powers. The negative exponents are $1,5,6,19,20,24$.

## 7. One good prime recovers the full dyadic test on the rational group

The sparse functional in §6 has an additional property. One can choose a **single** prime and a labelling as in that section so that the binary signs of all the $U_i(V)$ there determine the entire dyadic logarithm vector of $V$, modulo constants, **simultaneously for every** $V\in J(\mathbb Q)$. This gives a version of §3 with a single good place and more than one bit of output. The existence proof needs no generators of the rational group.

### A dual basis

Let $G=(\mathbb Z/n)^\times$ and $\sigma_a(x)=x^a$. For the particular Cartesian support functional $\lambda$ in §6, the map
$$
             B_2\longrightarrow\mathbb F_2^G,\qquad
 z\longmapsto (\lambda(\sigma_a z))_{a\in G}                         \tag{7}
$$
is an isomorphism. It sends $1$ to the all-ones vector.

First take $n=p^e$. For $e=1$ the powers $x^i$ for $1\le i<p$ are a basis and the functionals permute the coordinate indicator at $1$. For $e\ge2$ decompose the power span into the span $L$ of $x^{pi}$ and the span $H$ of $x^i$ for $p\nmid i$. These are complementary. Indeed the only relations on the $p^e$ powers are the disjoint fibre sums of length $p$ from (5), by dimension. None mixes the two parts. The subgroup of order $p$ given by $a\equiv1\bmod p^{e-1}$ acts trivially on $L$. Its sum acts as identity there and as zero on $H$ by the same fibre relations. Thus the span of the translates of $\lambda$ also contains their projections onto both dual summands.

On $L$ the support rule for $f(pi)$ is exactly the rule for $p^{e-1}$, giving the whole dual by induction. On $H$ the support is just $1,1+p^{e-1}$. Its translates are adjacent pairs in the cyclic orders on the fibres of units modulo $p^{e-1}$, using multiplication by $1+p^{e-1}$. Adjacent pairs span all even vectors on each fibre, exactly the dual of $H$. This proves (7) at prime powers. For general $n$ the tensor product over $\mathbb F_2$ of the prime-power algebras identifies with $B_2$ by CRT, with the respective generators going to $x$ raised to the CRT idempotents. These powers generate and the dimensions agree. Both the functional and its translates are tensor products by construction. This proves (7).

### A finite field extension independent of the rank

Take a finite rational prime set $S$ containing 2, all primes through $n$, and all primes dividing the numerator of $\operatorname{disc}B$ or $R$ in §4. In $K^\times/K^{\times2}$ let $A_S$ consist of classes with even valuation away from $S$. This is a finite $G$-stable space. Indeed recording valuation parities over $S$ has finite image. In its kernel divide the principal ideal exponents by two and take the ideal class. This maps into the two-torsion of the class group, with kernel represented by units modulo squares. Use finiteness of the class group and finite generation of units ([Milne ANT, §§4–5](https://www.jmilne.org/math/CourseNotes/ANT210.pdf#page=70)).

Every rational class $V$ has an evaluation vector in $K^\times$ whose entries, after multiplication by **one rational scalar**, lie in $A_S$. Indeed §3 shows that above each prime outside $S$ all valuations have the same parity, since the local scalar there is rational over $\mathbb Q_p$ and the extension is unramified. Multiply by the product of the finitely many rational primes where this parity is odd. The vector remains equivariant. The individual $F_n(\zeta_n^i)$ for $i\ne0$ already belong to $A_S$ by the choice of $R$.

Repeat §6 adjoining square roots for a basis of $A_S$ and imposing the functional $\lambda\circ\ell$ on that space. The field is Galois over $\mathbb Q$ by stability. For a resulting split prime $l$ outside $S$ with the specified Frobenius at a place above $l$, let $b_i$ be 0 for a square angular component and 1 for a nonsquare angular component of the normalized $U_i(V)$ at that place. Equivalently, take the quadratic character after removing an even power of $l$ from this entry. Then
$$
              b_{ai}=\lambda(\sigma_a\ell(U_i(V)))\qquad(a\in G).
$$
This uses equivariance of a rational divisor and the local Frobenius formula for square roots of units. For each $i$ the observed signs therefore give all coordinates of (7), even when some indices repeat. Invert (7) to recover $\ell(U_i(V))$ and project to the chosen dyadic place. A change in the common rational scalar shifts the observed vector by a constant, which maps back to a constant by (7). Passing to the quotient gives exactly the test of §2 of the rank note. In particular $\psi$ is a fixed binary linear combination of the signs at this prime.

This identification **does not constrain the free part of the rational image**. In fact the signs attached to a hypothetical point at $X=-M$ are already realized by the explicit evaluation vector, up to the common scalar, whether or not the point exists. The single prime obtained here need not be as small as the example of §6. The same Python script verifies the ranks of (7) on the power basis as $20,42,252,2052$ in the four examples. The numerical prime at $n=25$ is only checked on the individual values of §6, not on $A_S$.

# Simultaneous cancellation of the cyclotomic signs with stationary split pairs

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7638227109), exploration, node `target`. Refutation of an auxiliary implication. Compare #337 (stationary interpolation at larger degree), #473 (a pair in an odd-degree field), #475 (multinorm approximation), #664 (actual collisions) and #689 (uniformizer and unit signs). The construction below imposes a bound on **all** new resultant valuations and high-order local stationarity at every new odd-depth place simultaneously.

## The obstruction

Let $n=q^k$ with $q$ an odd prime, $k\ge2$ even and $3M/2<n<7M/4$ for $M=2^{\lfloor\log_2 n\rfloor}$. Write
$$
L=\operatorname{lcm}(1,\dots,n),\quad A=L F_n,\quad
G=1+X+\cdots+X^{n-1},\quad
R(P)=\operatorname{Res}(G,P).
$$
Thus $A'=LG$ and $\operatorname{disc}(F_n)=nL^{1-n}R(A)$. The squareclass question is exactly about $R(A)$.

Fix a finite set $S$ of rational primes containing $2,q$ where $R(A)$ is locally square. This always allows $S=\{2,q\}$, as checked below. Prescribe arbitrary positive coefficient precisions at $S$, an arbitrary lower bound $B$ and any positive integer $m$. There exists $P\in\mathbb Z[X]$ with the following properties.

* Its degree is $n$, constant coefficient $L$, leading coefficient $L/n$, and it agrees with $A$ coefficientwise to the prescribed precisions.
* $R(P)$ is a nonzero square. Outside $S$ it has exactly $2k+1$ prime divisors, all greater than $B$, each of valuation **two**.
* At $k+1$ of these primes, $p\equiv1\pmod n$, exactly two nonidentity $n$-th roots have positive depth. Both depths are one. For each $j<k$, $j\ge1$, one prime joins a root of order $q^j$ to one of order $q^k$. The last two primes give a conjugate pair and a generator-related pair respectively at the top level. At the other $k$ primes there is a single linear place of depth two, one prime per conductor.
* At both roots $x\in\mathbb Z_p$ of each depth-one pair, one can impose
  $$
  P^{(i)}(x)\equiv A^{(i)}(x)\pmod {p^m},\qquad 1\le i\le (n-5)/2.
  $$
  In particular both are exactly double roots of $P\bmod p$, since $A''(x)=L G'(x)$ is a unit. At primes in $S$ the coefficient precision can be increased to retain all nonzero field valuations and any fixed derivative precision.

For $S=\{2,q\}$ one can instead have exactly $2k$ new primes by omitting the conjugate pair. Thus at degree $q^2$ two split pairs and two singletons of depth two suffice for simultaneous cancellation of the signs, to arbitrary precision at both mandatory primes.

Here depth means the valuation of the value at an actual root of unity, normalized to give one on a local uniformizer. The roots in a pair are distinct. The supplementary depth-two places have even depth and no derivative condition. No claim is made about the squareclass of $\operatorname{disc}(P)$. The derivative identity used to identify the target discriminant with a resultant applies to $F_n$.

This gives simultaneous realizations of **all** the sign equations of #689 at every decimation. Indeed, take the prescribed precisions at least 3 at 2 and at least 1 at $q$. The dyadic unit digits and the values at the ramified places agree with the actual ones. All other inputs to those reciprocity equations are the odd valuations of the constructed elements. Each new rational row has even valuation, including rows that contain marked ideals. Thus no contradiction follows from those sign equations, the local square tests in $S$, and the listed local contacts alone.

## Local preparations

At 2 the reductions of $A$ at the critical roots are units. To see the square norm, write $x=z^{M/4}$ at an $n$-th root $z\ne1$. Modulo 8,
$$
M F_n(z)=x^4\big[1+2(x^{-2}-x^2)+4(x^{-3}+x^{-1}+x)\big].
$$
Only the indicated denominators contribute. Multiplying at $z$ and $z^{-1}$ gives $1+4(x^3+x^{-3}+x^4+x^{-4})$. The two complete nonidentity root sums with exponents 3 and 4 are both $-1$ since $n>3$. Thus the full product is 1 modulo 8, also after restoring the odd scalar to the even power $n-1$. At $q$, $A$ reduces at every critical root to $L/q^k$, a unit, and the exponent $n-1$ is even. This verifies the two mandatory local tests.

Put $K_j=\mathbb Q(\zeta_{q^j})\subset K=K_k$, $E=K^+$ and choose a generator $\sigma$ of the cyclic group of $K/\mathbb Q$. Norms at a rational prime use all factors of the corresponding étale algebra. Write $a_j=A(\zeta_{q^j})$. The $a_j$ are nonzero by their dyadic reductions. The product of their rational norms equals $R(A)$.

For each $p\in S$, form
$$
Y_p=a_k/\prod_{j<k} a_j\quad\text{in }(K\otimes\mathbb Q_p)^\times.
$$
Its norm is square, since $b_j=[K:K_j]=q^{k-j}$ is odd and the quotient of this norm by $R(A)$ is $\prod_{j<k}N_{K_j/\mathbb Q}(a_j)^{-1-b_j}$. Choose a square root $s_p$ of the norm. It is a local norm from $E$. Indeed the local Artin image of $s_p$ in the decomposition group of $K$ has square 1 and hence lies in $\{1,\text{complex conjugation}\}$. In the quotient for $E$ the image is trivial. The norm image for a product of conjugate completions equals the norm image from any one of them.

Choose $D_p$ in the local algebra of $E$ of norm $s_p$. Then $N_{K/\mathbb Q}(Y_p/D_p)=1$ locally, so cyclic Hilbert 90 gives
$$
Y_p=D_p W_p/\sigma W_p.
$$
For a product of completions one solves successively along the cyclic permutation of components, with ordinary Hilbert 90 for the stabilizer on returning to the starting component. These local facts are the cyclic ingredients of #475. See [Milne, Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf), local reciprocity and II, Corollary 1.23.

## Choosing a single new prime with prescribed local values

In a number field $J$, prescribe local nonzero values at all places above a finite set of rational primes, with any finite accuracy, and optionally prescribe real signs. There is a global element approximating them whose fractional ideal away from the chosen places is **one prime of absolute degree one with exponent one**, above an arbitrarily large rational prime.

To prove this, first use weak approximation to obtain $c$ with the required local values and signs. Write $(c)=I C$ where $I$ is supported on the chosen places and $C$ is coprime to them. Choose a ray modulus of sufficiently high exponents at those places, including the specified real places. In the ray class of $C$ take a degree-one prime $P$ above the bound. Then $P/C=(u)$ for $u$ locally close to 1 and positive at the required real places. The element $cu$ works. Existence follows by Chebotarev in the ray class field, since the higher-degree primes have Dirichlet density zero. See [Cobbe, Theorem 1.2.7 and footnote](https://www.unibw.de/timor/mitarbeiter/cobbe/cobbe-steinitz-classes-of-tamely-ramified-Galois-extensions-of-algebraic-number-fields.pdf#page=19). Each use can avoid all earlier rational primes.

Apply this construction over $K$ to each $a_j$ for $j<k$, obtaining $U_j$, and to the $W_p$, obtaining $W$. Apply it over $E$ to the $D_p$, obtaining $D$. All the new rational primes for $K$ split completely there. We can also ensure that the degree-one prime for $D$ splits in $K$ as follows.

At $q$ the local norm $s_q$ is a unit, so $D$ is a unit at the unique place above $q$. Write the absolute norm of $D$ in absolute value as $c_0 p_D$ with $c_0=\prod_{p\in S}p^{v_p(s_p)}$. Every $p\ne q$ in that product satisfies $p^{v_p(s_p)}\equiv\pm1\pmod n$, since the residue degree in $E$ divides the exponent. Hence $c_0\equiv\pm1\pmod n$, allowing denominators prime to $q$. Local reciprocity for $\mathbb Q_q(\zeta_{q^k})$ gives $s_q\equiv\pm1\pmod n$ because $s_q^2$ is a unit norm from $K$. Prescribe the sign of the global norm of $D$ by its real signs so that $\operatorname{sign}(N D)c_0\equiv s_q\pmod n$. Local approximation at $q$ then forces $p_D\equiv1\pmod n$.

## Building the critical values

Take nonzero $V_j\in K_j$ to be chosen last, and set
$$
y_j=N_{K/K_j}(U_j)V_j^2\quad(j<k),\qquad
y_k=\left(\prod_{j<k}U_j\right) D\frac{W}{\sigma W}V_k^2 .
$$
The rational product of norms is exactly
$$
\left(N_{E/\mathbb Q}(D)\prod_{j<k}N_{K/\mathbb Q}(U_j)
                  \prod_{j\le k}N_{K_j/\mathbb Q}(V_j)\right)^2.
$$
At $S$ choose $V_j$ near $a_j^{(1-b_j)/2}$ for $j<k$ and $V_k$ near 1. These prescriptions make $y_j$ arbitrarily close to $a_j$. All indices in products over layers start at 1.

At each new prime from the previous step prescribe unit $V_j$ everywhere except at the denominator place of $W/\sigma W$, where $V_k$ must have valuation one. Consequently:

* The prime of $U_j$ contributes once below in $K_j$ and once in $K$. The relative residue degree is one.
* The prime of $D$ splits in two in $K$, with depth one at both places.
* The two valuations $+1,-1$ from $W/\sigma W$ become $+1,+1$ after the square correction.

In each of these $k+1$ split rows the values at all nonidentity $n$-th roots are independent local coordinates. Denote the two marked roots by $x,y$. At every other root we can freely prescribe a unit in the squareclass of its current value by choosing the corresponding coordinate of $V_j$. At $x,y$ we may choose any depth-one targets in the required squareclasses, with the indicated adjustment at the denominator place. We next show how to impose the contact conditions while making those choices.

## Nearly half the degree in derivative conditions at both roots

Work over $\mathbb Z_p$ at one of the split rows. Put $h=(n-5)/2$ and
$$
J(X)=X(X-x)^{h+1}(X-y)^{h+1},\qquad \deg J=n-2.
$$
Choose depth-one targets $t_x,t_y$ as above. Interpolate a polynomial $P_0$ with the prescribed leading coefficient, constant coefficient and
$$
P_0\equiv A-A(z)+t_z\pmod{(X-z)^{h+1}}\quad(z=x,y).
$$
Indeed subtract the leading monomial and apply CRT modulo the factors of $J$. The differences of $0,x,y$ are units. Adding a scalar times $J$ first makes $P_0(u)$ a unit for every other nonidentity root $u$, since each excludes only one residue for that scalar.

Vary
$$
P_0(X)+v J(X)(1+t X).
$$
The endpoints and contacts are preserved. For each remaining root $u$ this gives an affine form in $v$ over $\mathbb F_p$. Choose $t$ so that the slopes are nonzero and the affine forms have distinct zeros. Each slope eliminates one $t$. For two distinct roots $u,w$, equality of zeros requires
$$
\frac{P_0(u)}{J(u)}(1+t w)=\frac{P_0(w)}{J(w)}(1+t u).
$$
This excludes at most one $t$ since the two nonzero ratios cannot satisfy the equality identically. All the split primes can be chosen above any bound depending on $n$ before this step.

For $r=n-3$ such affine forms $f_i$, any prescribed signs $\epsilon_i$ occur simultaneously for some $v$ once $p$ is sufficiently large in terms of $n$. Expand
$$
2^{-r}\sum_{v\in\mathbb F_p}\prod_i(1+\epsilon_i\chi_p(f_i(v))).
$$
The empty term gives $p/2^r$. Every nonempty product has only simple zeros, so the multiplicative Weil bound gives total error at most $r\sqrt p$ after normalization (Lidl–Niederreiter, *Finite Fields*, Theorem 5.41). Removing the zeros costs at most $r$. Choose the primes so that $p/2^r>r\sqrt p+r$ and $p>2n^2$. Thus one polynomial in the pencil realizes the required local squareclasses. Each unit quotient with square residue has a square root over $\mathbb Z_p$. At the marked coordinates the quotient has the prescribed even valuation and square unit. These are the local specifications for the $V_j$.

## Global interpolation and the exact missing hypothesis

Apply the single-prime approximation lemma once per $V_j$, now including all the split rows among the prescribed places and avoiding all previous primes. Each new prime is degree one in $K_j$ and gives just one ideal of depth two in $y_j$. At all other places outside $S$ and the prescribed rows each $y_j$ is a unit. At $S$ it is integral by sufficiently close approximation.

The evaluation lattice for the free coefficients of $X,\ldots,X^{n-1}$ in a polynomial with fixed endpoints is the image of
$$
X\mathbb Z[X]_{<n-1}\longrightarrow\prod_{j=1}^k\mathcal O_{K_j}.
$$
It has full rank and becomes an isomorphism away from $q$. Indeed $X$ is invertible modulo $G$, each cyclotomic integer ring is generated by its root of unity, and at any prime other than $q$ the factors of $G$ are pairwise coprime by separability of $X^n-1$. At $q$ take enough extra digits to absorb the finite index, using the tuple of $A$ as the center. After subtracting the fixed endpoints, invert the map over $\mathbb Q$. The resulting coefficients are integral at every prime, hence integers. At each pair the interpolation inverse preserves $p$-adic precision. Taking the local accuracies sufficiently high gives the claimed derivatives modulo $p^m$ and preserves both depths. The construction works with arbitrary finite extra precision because all rational maps used above are continuous at the chosen nonzero inputs.

For the smaller variant, suppose each $s_p$ can be chosen to be a norm from $K$ itself. At 2 the norm of the local unit group is surjective by unramifiedness, and at $q$ choose the sign of $s_q$ congruent to 1 modulo $q^k$, using the local cyclotomic norm criterion. Thus this holds for $S=\{2,q\}$. Write $s_p=N_K(\gamma_p)$ locally, use $\gamma_p^2$ in place of $D_p$ in the Hilbert 90 step, omit global $D$ and prescribe $V_k$ close to $\gamma_p$ at $S$. The conjugate pair disappears, and every remaining step goes through. For $k=2$ this has one cross-conductor pair, one pair in the top field related by $\sigma$, and two depth-two singletons.

This proves the asserted square-resultant construction. Taking $B>|R(A)|$ guarantees $P\ne A$. It pinpoints a restriction that cannot be replaced by the local contact tests. If $G\mid P'$ in characteristic zero, then $G\mid(P-A)'$, but $\deg(P-A)\le n-1$ and $\deg G=n-1$. Hence $(P-A)'=0$ and the constant term gives $P=A$. The step still needed for Yamamura is to exploit the **simultaneous characteristic-zero identity** $A'=LG$ or other exact harmonic information to rule out cancellation. The construction has uncontrolled height and does not produce a second polynomial with that identity.

## Verification

[SplitPairStationarity.lean](../../Yamamura/Research/SplitPairStationarity.lean) checks the square product algebra, the distinct-slope exclusion, preservation of the two contacts by the pencil, and global derivative rigidity. The ray-class, norm, interpolation and character-sum arguments are written mathematics. No finite search enters the obstruction. Replay with `python3 scripts/verify.py --report .lake/imports.json`.

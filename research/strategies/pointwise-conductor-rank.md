# Exact valuation rank at each odd square

Mathematical proof candidate for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
graph node `odd-composite-witness`. The input degree is arbitrary.
All ranks below are in characteristic zero. In particular the results
still allow even rational valuations of the full product.

## 1. Statements

For an odd square $n=m^2$ put
$$
 L=\operatorname{lcm}(1,\dots,n),\quad
 A(X)=L\left(1+\sum_{j=1}^n X^j/j\right),\quad
 a_D=A(\zeta_D),\quad
 R_D=N_{\mathbb Q(\zeta_D)/\mathbb Q}(a_D)
     =\operatorname{Res}(\Phi_D,A)\qquad(1<D\mid n),
$$
with compatible roots of unity. Let $\tau$ count divisors and $\omega$
count distinct prime factors. The conclusions hold for all sufficiently large $n$
without any restriction on its dyadic quarter or any GRH input.

1. The rational valuation matrix $V=(v_p(R_D))_{p,D}$ satisfies
   $$
   \operatorname{rank}_{\mathbb Q} V
      \ge \tau(n)/4-1/2-O(\tau(n)\log(2\tau(n)\log n)/\log n).
   $$
   In particular along any sequence with $\tau(n)\to\infty$,
   the rank is at least $(1/4-o(1))\tau(n)$ even after deleting all rows $p\mid n$.
2. For **every** prime power $Q=q^t\mid n$, $t\ge1$, there is a
   signed valuation matrix defined in §3, supported on primes
   $p\equiv1\pmod Q$. Its rank over the faithful character field is at least
   $$
      \frac{\tau(n/Q)}{4}
        \left(1-\frac{\log Q}{\log n}\right)
        -o(\tau(n/Q))-O(1)
   $$
   uniformly in $Q$. This gives a matching of at least that many
   distinct primes to distinct conductors $D$ divisible by $Q$,
   with $p\mid R_D$ and nonzero signed contribution at the matched entry.
   Removing any $s$ specified primes costs at most $s$ in either rank.

For example, fix $0<\delta<1$ and take **any** $n=q^e$ with $e$ even and
$e\to\infty$. Taking $t=\lceil(1-\delta)e\rceil$ gives
$(\delta^2/4-o(1))e$ distinct primes $p>n^{1-\delta}$ on distinct actual
layers. For a general odd square with $\tau(n)\to\infty$, taking $q$ the
least prime divisor and $t=1$ gives $(1/6-o(1))\tau(n)$ such matches
with $p\equiv1\pmod q$ and $p\nmid n$. Indeed $q=n^{o(1)}$ because
the number of prime factors counted with multiplicity tends to infinity,
$\tau(n/q)\ge 2\tau(n)/3$, and $\omega(n)=o(\tau(n))$.

The proof combines a short multiplicative relation test using the second
band (compare [#458](https://github.com/porarrirr/yamamura-conjecture/pull/458))
with the faithful signed rows of
[#885](https://github.com/porarrirr/yamamura-conjecture/pull/885).
The new step is to allow a different coefficient bound for each layer,
count products in the resulting box and compress their divisors to
independent rows. The pointwise rank grows with the number of layers.
[#739](https://github.com/porarrirr/yamamura-conjecture/pull/739),
[#740](https://github.com/porarrirr/yamamura-conjecture/pull/740) and
[#917](https://github.com/porarrirr/yamamura-conjecture/pull/917)
study stronger square-class conclusions on selected families.

## 2. Rational rank

All logarithms are natural. Let $M_2=\prod_{n/3<p<n/2}p$ over primes.
By the prime number theorem we can take $n$ large enough that
$$
 \log L\ge n/2,\quad \log(L(1+H_n))\le2n,\quad
 M_2>2\cdot3^{n/100},\qquad H_n=\sum_{j=1}^n1/j,
$$
and that there is a prime between $n/2$ and $n$. At $z^n=1$,
$$
 A(z)/L=1+\int_0^1 (1-x^n)\frac{z}{1-xz}\,dx .
$$
This follows by summing the finite geometric series before integration.
The real part of $z/(1-xz)$ is at least $-1/(1+x)$, using monotonicity
in $\Re z$. Thus $1-\log 2\le|A(z)/L|\le1+H_n$. In particular
$R_D>0$ by conjugate pairing, $\log R_D\le2n\varphi(D)$ and
$$
 |\log R_D-\varphi(D)\log L|\le 2\varphi(D)\log n.
$$

Set $k=\tau(n)$ and $H_D=\lfloor n/(100k\varphi(D)\log n)\rfloor$.
We claim all products $\prod_D R_D^{c_D}$, $0\le c_D\le H_D$ integral,
are distinct. An equality would give a relation with differences
$x_D$ satisfying $\sum_D\varphi(D)|x_D|\le n/(100\log n)$.
Taking logarithms gives $|(\sum_D\varphi(D)x_D)\log L|\le n/50$,
so $\sum_D\varphi(D)x_D=0$.

For $p\mid M_2$ we have $p^2>n$, $p\nmid n$ and
$$
 A(z)\equiv (L/(2p))z^p(2+z^p)\pmod p .
$$
The scalar is a unit, and the norm of $\zeta_D$ is 1. Clearing denominators
**before** reduction, and writing $x_D^\pm=\max(\pm x_D,0)$, we get
$$
 \prod_D\Phi_D(-2)^{x_D^+}\equiv
 \prod_D\Phi_D(-2)^{x_D^-}\pmod {M_2}.
$$
This uses only equal scalar exponents and the permutation of primitive roots
by $z\mapsto z^p$. Both products have absolute value at most
$3^{\sum_D\varphi(D)|x_D|}$, so the congruence is equality.

For each odd $D>3$ the Bang–Zsigmondy theorem applied to $2^{2D}-1$
supplies a prime $\ell$ with $\operatorname{ord}_\ell(-2)=D$.
The largest $D>3$ with $x_D\ne0$ then has a prime divisor of
$\Phi_D(-2)$ dividing no smaller $\Phi_{D'}(-2)$, by the order.
Thus every such $x_D$ is zero. The exceptional conductor 3 causes
no problem since $\Phi_3(-2)=3$.

Let $r=\operatorname{rank}_{\mathbb Q}V$. Selecting $r$ independent
rows recovers every valuation vector in the column span. Each selected
coordinate of a product lies between 0 and $2n^2$, by the bound on
$\log R_D$ and the box widths. Unique factorization and positivity give
$$
 (2n^2+1)^r\ge\prod_{1<D\mid n}(H_D+1)
 \ge \frac{n^{k/2-1}}{(100k\log n)^{k-1}}.
$$
Here $\prod_{D\mid n}D=n^{k/2}$ and $\varphi(D)\le D$.
This proves the first assertion, using the elementary $\tau(n)=n^{o(1)}$
and $3^{\omega(n)}\le\tau(n)$ for odd squares.

## 3. Ranks constrained to split primes

Fix $Q=q^t\mid n$ as above and put $E=\mathbb Q(\zeta_Q)$,
$h=\varphi(Q)$, $d=\varphi(h)$, $B=2^{\omega(h)-1}$. The cyclic
group $G=\operatorname{Gal}(E/\mathbb Q)$ has generator $\sigma$.
Choose $u_\ell\in G$ of order $\ell$ for each prime $\ell\mid h$, and let
$$
 \Delta=\prod_{\ell\mid h,\ \ell\ {\rm prime}}(1-u_\ell)\in\mathbb Z[G].
$$
Its positive and negative coefficient sums have absolute value $B$,
since the chosen cyclic subgroups form a direct product. The factor
for 2 is $1-$complex conjugation. Let $\mathcal D=\{D\mid n:Q\mid D,\ D>3\}$,
$s=|\mathcal D|$ and, for $D\in\mathcal D$, put
$$
 r_D=\varphi(D)/h,\quad b_D=N_{\mathbb Q(\zeta_D)/E}(a_D),
 \quad \beta_D=N_{\mathbb Q(\zeta_D)/E}(2+\zeta_D).
$$
If $s=0$ the rank is zero. Otherwise, for each prime $p\equiv1\pmod Q$
choose a place $P_p$ over $p$ and take a primitive $h$th root $\xi$.
Our matrix over $F=\mathbb Q(\xi)$ is
$$
 W_{p,D}=\sum_{i=0}^{h-1} v_{\sigma^iP_p}(b_D)\xi^i.
$$
Changing $P_p$ multiplies one row by a root of unity. Conjugation acts
by $-1$ here, so these entries are differences of opposite depths.
A nonzero entry entails $p\mid R_D$ by integrality and norm transitivity.

In multiplicative group-ring notation set
$z_{D,i}=b_D^{\sigma^i\Delta}$ for $0\le i<d$.
The valuations of these elements are supported on $p\equiv1\pmod Q$.
Indeed the decomposition group of any nonsplit prime contains some
$u_\ell$, which kills that entire valuation vector through the factor
$1-u_\ell$. The prime $q$ is totally ramified and the same argument applies.
At a split prime, encode an integral valuation vector as a polynomial
in $\sigma$ by indexing from $P_p$. The image of $\Delta$ in $\mathbb Q[G]$
has support exactly on faithful characters. Every nonfaithful character
is trivial on some subgroup of prime order and every faithful one
is nontrivial on all of them. Equivalently, in
$\mathbb Q[X]/(X^h-1)$ only the $\Phi_h$ factor survives.
Thus the image has dimension $d$ and evaluation at $\xi$ is injective
there. In particular $d$ rational coordinate positions of the original
length-$h$ vector suffice to recover it. We count those integer entries
directly, without any height estimate in $F$.

### Injectivity in a box

Set $T_D=\lfloor n/(100Bds r_D)\rfloor$. We claim that the elements
$$
 \prod_{D\in\mathcal D}\prod_{0\le i<d} z_{D,i}^{c_{D,i}},
 \qquad 0\le c_{D,i}\le T_D\quad\text{integral},
$$
are distinct. Suppose two are equal, subtract exponents and write
$U_D=\Delta\sum_{i<d}x_{D,i}\sigma^i$. Let $U_D^+,U_D^-$ be its
coefficientwise positive and negative parts. Each has coefficient sum
at most $BdT_D$, and those sums are equal. We have an equality of
integral products $\prod_D b_D^{U_D^+}=\prod_D b_D^{U_D^-}$.

Put $y_D=N_{\mathbb Q(\zeta_D)/E}(\zeta_D)$, a root of unity of order
dividing $D$. Reduction at a first-band prime $n/2<p<n$ gives
$b_D\equiv(L/p)^{r_D}y_D^p\pmod{p\mathcal O_E}$, taking the product
over the relative Galois group. Hence $(\prod_D y_D^{U_D})^p\equiv1$.
The order divides $n$, which is prime to $p$, so reduction is injective on
these roots of unity. We get $\prod_D y_D^{U_D}=1$.

For every $p\mid M_2$ the corresponding formula is
$$
 b_D\equiv(L/(2p))^{r_D}y_D^p\sigma_p(\beta_D)\pmod{p\mathcal O_E},
$$
where $\sigma_p(\zeta_Q)=\zeta_Q^p$. The congruences follow in the
larger cyclotomic field and descend because
$p\mathcal O_{\mathbb Q(\zeta_D)}\cap E=p\mathcal O_E$.
Cancel the unit scalars and monomials and apply $\sigma_p^{-1}$.
The abelian group action commutes with $U_D^\pm$. We obtain
$$
 \prod_D\beta_D^{U_D^+}-\prod_D\beta_D^{U_D^-}
             \in M_2\mathcal O_E .
$$
At every complex embedding the absolute value of this difference is
at most $2\cdot3^{\sum_D r_D BdT_D}\le2\cdot3^{n/100}<M_2$.
The absolute norm forces equality to zero.

Choose the largest $D$ with $U_D\ne0$, and a nonzero coefficient
at $g\in G$. Extend $g$ to a cyclotomic automorphism $\tilde g$
at level $D$. For a primitive prime divisor $\ell$ of $2^{2D}-1$,
choose a prime above $\ell$ where $\tilde g(\zeta_D)$ reduces to $-2$.
This is possible since $-2$ has order $D$ and $\ell\nmid D$.
At its restriction to $E$, precisely $g(\beta_D)$ among the
$G$-conjugates vanishes. Indeed these products partition all primitive
roots, and their reductions remain distinct. No factor from a smaller
$D'$ vanishes there, since this would require $(-2)^{D'}=1$ modulo $\ell$.
This contradicts the equality after cancellation of common powers.
Therefore all $U_D=0$. Evaluation at $\xi$ now gives
$\sum_{i<d}x_{D,i}\xi^i=0$, forcing each integer coefficient to be zero
by $[F:\mathbb Q]=d$. This proves injectivity. Conductor 3 was
omitted here because separation of its conjugates by this argument
would require a primitive divisor of $2^6-1$.

### Counting

Let $r=\operatorname{rank}_F W$. Choose $r$ independent rows.
The evaluated valuation vectors of the products lie in the column
span of $W$, so these $r$ rows suffice to recover them. By the faithful
projection, $dr$ integer coordinates recover all their ideal divisors.
For each coordinate its absolute value is bounded by
$$
 \sum_D 2BdT_D\frac{2n\varphi(D)}{\log 2}
 \le n^2 h.
$$
This crude bound contains an extra $h$. We remove it by summing over
the distinct translates $\sigma^i$ **before** bounding their valuations.
For a fixed $D$, fixed term of $\Delta$, and fixed split place, the $d$
translates use different places. Their nonnegative depths sum to at
most $\log R_D/\log 2$. Consequently each coordinate has absolute value
at most
$$
 \sum_D 2BT_D\frac{2n\varphi(D)}{\log 2}
 \le n^2 h/d.
$$
Two products with identical ideal divisors differ by a global unit.
At every complex embedding both products have absolute value 1
because $\Delta$ contains the conjugation difference. By Kronecker's
theorem the quotient is a root of unity. There are $2Q$ such elements
in $E$. Thus
$$
 2Q\,(2n^2h/d+1)^{dr}\ge\prod_{D\in\mathcal D}(T_D+1)^d.
$$
Finally $d r_D\le D$, $B\le\tau(h)=n^{o(1)}$, $h/d\le\tau(h)=n^{o(1)}$,
and $s\le\tau(n)$. The sum of $\log(n/D)$ over all $Q\mid D\mid n$
equals $\tfrac12\tau(n/Q)\log(n/Q)$. Omitting the possible $D=3$
costs at most $\log n$. Taking logarithms proves the second assertion.
An invertible minor has a nonzero determinant term, yielding the stated
matching.

## 4. What still needs to be proved

For the odd-square target, the conductor identity in
[TruncatedLogConductorProduct.lean](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
requires an odd entry of $V\mathbf 1$. A characteristic-zero minor need
not have odd determinant, and even a nonzero minor modulo 2 need not
detect that specific column sum. The next problem is arithmetic control
of parity loss and cancellation at these actual layers. The split primes
above are primes of support, with no assertion that their total rational
valuations are odd.

## 5. Finite checks

Run `python3 Yamamura/Research/check_pointwise_conductor_rank.py` with assertions
enabled (Python 3.12.16, standard library). The 12 triples in `main` use
$n=25,49,81,225,441$. The script multiplies the conjugates in the integral
cyclotomic quotient and compares both band formulas at every eligible prime
(196 first-band and 72 second-band reductions). It also tests 132 individual
conjugate isolations and 174 decomposition group cases for prime powers
through 81. A discrepancy in the relative norm, the unique vanishing
conjugate or the faithful projection fails an assertion. These checks
exercise the arithmetic identities only. The asymptotic rank bounds
are paper arguments.

# A short residue forced by a large harmonic orbit

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[Lean proof](../../Yamamura/Research/HarmonicOrbitJets.lean) ·
[integer checks](../../Yamamura/Research/check_harmonic_orbit_jets.py)

Write $L_n=\operatorname{lcm}(1,\ldots,n)$, $F_n(X)=1+\sum_{i=1}^n X^i/i$ and
$R_d(n)=\operatorname{Res}(\Phi_d,L_nF_n)$.
The constant term of $F_n$ is 1 throughout.

* **Lean (§§1–2).** Suppose $p\le n$ is prime, $d>1$, $p\nmid d$ and
  $p\mid R_d(n)$. Write $p^a\le n<p^{a+1}$ and $j=\lfloor n/p^a\rfloor$.
  A sufficiently large order modulo $d$ forces a short relation between
  $j$ and $d$. If $n=sd$, the same relation puts a small multiple of
  $p^a$ close to a multiple of $s$. The finite statements include the
  construction of the nonzero auxiliary polynomial.
* **Paper (§§3–4).** For an odd prime $q$ and fixed odd $b\ge1$ put
  $n=b^2q^2$. The primes $p\le n$ dividing some $R_{qe}(n)$, $e\mid b^2$,
  with $\operatorname{ord}_q(p)\ge q^{2/3+\epsilon}$ have total logarithmic
  weight $o(q)$, for every fixed $\epsilon>0$. This includes even valuations.
  For $b\ge3$, take the product over $d\mid b^2$, $d>1$, and its complement
  among the nontrivial divisors of $n$. Up to weight $o(q)$, all their
  common prime factors through $n$ have order between
  $q^{1/2-\epsilon}$ and $q^{2/3+\epsilon}$ modulo $q$.

No section assumes RH or GRH. All estimates are for a specified root, with
no averaging over roots. The problem of finding an odd valuation in the
full product remains open.

## 1. The finite estimate

Use $\mathbb F_p[X]$ and $H=H_j=\sum_{i=1}^j X^i/i$. Only indices
divisible by $p^a$ survive in the reduction of $L_n F_n$, so
$$
 L_n F_n \equiv (L_n/p^a) H^{p^a} \pmod p .
$$
Here $1\le j<p$ and the scalar is nonzero. The first polynomial of the
resultant is monic, so the drop in the second degree does not change
vanishing. Its constant coefficient is 1. There is an irreducible $Q$
dividing both $\Phi_d$ and $H/X$, of degree $g=\operatorname{ord}_d(p)$.
In particular $g<j$. The declarations **leading_reduction**,
**actual_factor** and **actual_order_lt** prove these steps for every
leading digit. The degree of the irreducible factor uses Mathlib's
factorization theorem for cyclotomic polynomials over finite fields.

For positive integers $A,B,L,E,D$ assume
$$
 A\le p,\qquad AL\le j,\qquad D\le p,\qquad
 D(A+D)(B+L)<A B L E.                                             \tag{1}
$$
Use all $BE$ shifts $t=b'j+ud$ with $0\le b'<B$, $0\le u<E$.
Require that any two different index pairs give shifts at distance
at least $AL$. Then **separated_order** proves
$$
                       Dg\le A+(B+L)j+Ed .                    \tag{2}
$$

Here is why the spacing matters. The ambient polynomials are linear
combinations of
$$
              X^t (1-X)^i H^k,\qquad 0\le i<A,\quad 0\le k<L.
$$
Within one block the $AL$ terms after removing $X^t$ are independent
modulo $X^{AL}$. More generally take polynomials $P_i$, and give each
nonzero $P_i$ weight $1+\deg P_i$ and each zero polynomial weight 0.
If the weights sum to at most $N\le j$, and
$\sum_i(1-X)^i P_i(H)$ vanishes to order at least $N$ at zero,
then every $P_i=0$.

Indeed, choose $r$ with $P_r\ne0$ and apply $(1-X)\partial_X+r$.
Modulo $X^{N-1}$ this replaces $P_i$ by $P_i'+(r-i)P_i$ since
$(1-X)H'=1-X^j$. The weight at $r$ strictly decreases and all others
are nonincreasing. Induction from $N=0$ makes the new polynomials zero.
For $i\ne r$, the nonzero scalar $r-i$ forces $P_i=0$ by the leading
coefficient. Then $P_r'=0$, $\deg P_r<p$ and $P_r(0)=0$, a contradiction.
Apply this argument to the least shift with a nonzero coefficient block,
using the spacing to remove all later blocks. This proves injectivity.

Put $\Theta=X(1-X)\partial_X$. On each term it can increase $i$ by at most
one. It can increase $b'$ by one only by decreasing $k$ by one, from
$X(1-X)H'=X(1-X^j)$. In particular **$b'+k$ never increases**. Modulo $Q$,
$X^d=1$ and $H=0$. For each $0\le r<D$ the value of $\Theta^r$ applied
to our combination thus has a representative supported at exponents
$$
       i'+b''j,\qquad 0\le i'<A+D,\qquad 0\le b''<B+L.
$$
This is the source of $B+L$ in (1), independent of $D$. Even if there are
repeated exponents, the displayed rectangle bounds the number of
coefficients. By (1) two different coefficient arrays give identical
representatives for all $D$ iterates. Their difference gives a nonzero
$\Psi$ with $Q\mid\Theta^r\Psi$ for $0\le r<D$.

The factor $Q$ is separable and coprime to $X(1-X)$. Induction gives
$Q^D\mid\Psi$. For the step, if $Q^r$ divides both $\Psi$ and
$\Theta\Psi$ with $1\le r<p$, write $\Psi=Q^r U$. The product rule gives
$Q\mid r X(1-X)Q'U$, whence $Q\mid U$. The degree of $\Psi$ now gives (2).

## 2. From shifts to short residues

Let $8\le F\le g$, take positive $M,U$ with $d\le MF,\ j\le UF$ and
suppose $896 M^2 U\le j$. Then **actual_gap** gives integers
$$
 1\le u<16U,\qquad 0\le v<16M,\qquad
                     |ud-vj|<896M^2U .                        \tag{3}
$$
In fact take $A=D=56MU$, $L=B=16M$, $E=16U$. The inequality (1)
holds but (2) would imply $56 F\le56+48 F$. Two shifts must be
closer than $AL$. Their $u$ indices differ since $AL\le j$.
Subtract in the direction of increasing $u$. The index of $j$ cannot
strictly increase, yielding (3).

If $n=sd$, then **actual_residue** proves
$$
           d|up^a-vs|<(896M^2U+16M)p^a .                      \tag{4}
$$
Multiply (3) by $p^a$ and use $0\le n-jp^a<p^a$. The estimate (4) is
valid with an arbitrary lower bound $F$ on the actual order. This
matters when the order modulo a smaller divisor is known.

## 3. The large orders through the degree

This section and the rest of the note are paper arguments. Use an odd
prime $q$, an odd $1\le b<q$, $n=b^2q^2$, $e\mid b^2$, $d=qe$.
Set $f=\operatorname{ord}_q(p)$ for $p\ne q$. We count primes
$p\le n$ dividing $R_d(n)$ with $f\ge Y$. For
$$
                    Y\ge 100 b^{4/3} q^{2/3}
$$
the count is at most
$$
 \ll \tau(q-1) \log(2n)
    \left( \frac{b^4 e q^3}{Y^3}
          +\frac{b^2 q^{3/2}\log(2q)}{Y} \right) .              \tag{5}
$$
Here and below $\tau$ counts positive divisors. In a nonempty range
$Y\le q-1$, thus $b\le q^{1/4}/100^{3/4}$. Primes dividing $b$ need
a qualification if counted before testing the order in (1). In fact
none can contribute. If $p\mid b$ then $j<p\le b$ and any common root
of $H_j/X$ and $\Phi_{qe}$ has order divisible by $q$.
Indeed $\Phi_{qe}(X)\mid\Phi_q(X^e)$ over the integers, and the latter
forces its $e$-th power to have order $q$ in characteristic $p\ne q$.
Its degree is at least $f$, giving $f<j$, impossible here.

For all other primes $f\mid g$, so $f<j<p$. If $a\ge2$, then
$j^3<jp^a\le n$, contradicting the lower bound on $f$. Thus $a=1$,
$p>bq$ and $j<bq$. For a fixed $f\mid q-1$ put
$F=f$, $M=\lceil d/f\rceil$, $U=\lceil j/f\rceil$. Since
$896M^2U\le7168d^2j/f^3\le j$, (4) applies with $s=(b^2/e)q$ and gives
$$
       1\le u<32j/f,\qquad
       |up-vs|<7200\,nd/f^3.                                   \tag{6}
$$
Here $16M\le32d/f\le32d^2j/f^3$ and $p\le n/j$.
In particular $u<q$ by the lower bound on $f$. Modulo $q$ the residue
of $up$ must be close to zero, regardless of $v$.

We recall the elementary interval estimate. For a multiplicative coset
$zG$ of size $f$ modulo $q$ and an interval of $H$ consecutive integers
with $H\le q$, the number of residues in their intersection is
$$
                 Hf/q+O(\sqrt q\log(2q)).
$$
For any nonzero frequency the exponential sum over $zG$ is constant
on the $f$ multiples of that frequency by $G$. Orthogonality gives
the sum of squares of the absolute values over all frequencies as $qf$,
so each nonzero frequency costs at most $\sqrt q$. The interval
coefficient at a frequency of least absolute representative $r\ne0$
is bounded by $\min(H,q/(2|r|))$ by the geometric sum. Summing after
division by $q$ proves the estimate. If a longer interval is allowed,
the same upper bound follows from the trivial count $f$.

Partition $j$ into dyadic intervals $J\le j<2J$. The order-$f$ residues
are contained in the subgroup of size $f$ of $\mathbb F_q^\times$.
For each of the at most $64J/f$ possible $u$, apply the interval bound
to its coset and (6). Each allowed residue for $p$ occurs at most
$1+n/(Jq)\le 2b^2q/J$ times, since $J\le bq$. This gives
$$
 \ll \frac{b^2 q}f
       \left(1+\frac{f}{q}\frac{nd}{f^3}+\sqrt q\log(2q)\right)
$$
primes per dyadic interval and order. Summing proves (5). For fixed $b$,
$Y=q^{2/3+\epsilon}$, the logarithmic weight after summing over $e$
is at most
$$
                 q^{\max(1-3\epsilon,\,5/6-\epsilon)+o(1)}
$$
for $0<\epsilon<1/3$. We used only the elementary $\tau(k)=k^{o(1)}$,
which follows by bounding $a+1\le r^{\eta a}$ for large primes $r$ and
absorbing the finitely many small primes into a constant for each $\eta>0$.

## 4. What can cancel across a product of conductors?

Take $b\ge3$. Let $U_0$ be the product of $R_d(n)$ for $d>1$ dividing
$b^2$, and $V_0$ the product over the remaining $d>1$ dividing $n$.
Consider prime divisors of $\gcd(U_0,V_0)$ up to $n$, counted once
with weight $\log p$. We allow either valuation to be even. For
$0<\epsilon<1/5$ and $b\le q^{1/5-\epsilon}$, discard weight $o(bq)$.
Every remaining prime satisfies
$$
 \frac{q^{1/2-\epsilon}}{b^{3/2}}
       < f < b^{5/3}q^{2/3+\epsilon}.                            \tag{7}
$$
The statement concerns the weight outside this interval. For fixed $b$ the
factors depending on $b$ can be absorbed by reducing $\epsilon$.
In particular, if $q-1$ has no divisor in (7), then the entire
intersection through $n$ has weight $o(bq)$. For common **odd** valuations
one need only consider odd divisors. This follows from residue degrees
as in [#980, §3](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md).
The interval in the fixed-$b$ case improves the upper endpoint $5/6$
from [#983, §6](https://github.com/porarrirr/yamamura-conjecture/blob/19c88f0e54a67a2dcc6f8869df04c2bb3720cc4f/research/strategies/dilated-harmonic-roots.md)
and $3/4$ from [#985, §6](https://github.com/porarrirr/yamamura-conjecture/blob/05f597e6a32f16b5d1526d9909542dac9613aade/research/strategies/weighted-harmonic-orbits.md).
The latter also gives a pointwise $4/5$ exponent for the prime-root lower
layer. Here (5) allows exceptions and bounds their number. Its proof
uses just one logarithm, together with the separated powers of $X^d$.
The different upper bounds can be applied together.

Here is a derivation including the costs of the other ranges. We use
the two counts in [#980, §§3–4](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md)
in a form allowing logarithmic losses. Primes dividing $bq$ cost at
most $\log(bq)$.

1. For $f\le Z=q^{1/2-\epsilon}/b^{3/2}$, at most $Z\tau(q-1)$ residue
   classes modulo $q$ occur. Set $J=(qZ)^{1/3}$. Up to $n/J$, the number
   of integers in these classes is at most $Z\tau(q-1)(1+b^2q/J)$.
   Above $n/J$, we have $1\le j<J$. A prime divisor of $U_0$ here
   divides the nonzero integer
   $\operatorname{Res}(1+X+\cdots+X^{b^2-1},L_j H_j)$.
   Indeed, use the same coefficient reduction as in §1 and take the
   product over $d\mid b^2$, $d>1$. The polynomial $H_j/X$ has no
   complex root on the unit circle. Multiplication by $1-X$ gives 1
   minus a convex combination of $X,\ldots,X^j$ with positive
   coefficients. Equality at 1 in that combination forces $X=1$,
   where $H_j$ does not vanish. At unit roots each factor is bounded
   by $j!(1+\log j)$, giving logarithmic weight $O(b^2 J^2\log(2J))$
   after summation. The combined cost is $bq^{1-2\epsilon/3+o(1)}$.
2. For any $R_{q^2 e}$, $e\mid b^2$, put $g_2=\operatorname{ord}_{q^2}(p)$.
   We have $g_2<\min(p,n/p)$ by §1. For each $g_2\mid q(q-1)$ there are
   at most $g_2$ possible classes modulo $q^2$, using cyclicity of the
   unit group for an odd prime square. Thus the number $N$ of these
   primes is at most $g_2+b^2$. The unordered products of pairs with
   repetitions are distinct, in the same subgroup, and at most
   $n^2/g_2^2$. Consequently $N^2\le2(g_2+b^4q^2/g_2)$. Splitting
   at $g_2=(b^2 q)^{2/3}$ and using $g_2<bq$ gives weight
   $O((b^2+(b^2q)^{2/3}+\sqrt{bq})q^{o(1)})=o(bq)$.
3. All remaining factors of $V_0$ have $d=qe$. Apply (5) with
   $Y=b^{5/3}q^{2/3+\epsilon}$. For large $q$ the stated threshold
   holds. Summing over $e\mid b^2$ costs weight at most
   $(bq^{1-3\epsilon}+b^{1/3}q^{5/6-\epsilon})q^{o(1)}=o(bq)$.

This proves (7) without any splitting assumption. For example, if $b$
is fixed and $q-1=2^k r$ for an odd prime $r\ge q^{2/3+\delta}$ with
fixed $\delta>0$, the common odd valuations through $n$ cost $o(q)$.
No assertion on the infinitude of such primes $q$ is needed.

If the discriminant is square then $U_0,V_0$ have the same squarefree
part, by the [full product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
and nonvanishing. If a separate argument gives a lower bound $cm$ for
its logarithm, the primes in (7) together with those above $n$ must
supply at least $(c-o(1))m$. The lower bound here is conditional. An
example of sufficient hypotheses is given in
[#980, §2](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md).
Nothing in (5) or (7) assumes this additional input.

## 5. Reproduction and scope

Run from the repository root.

~~~sh
lake build Yamamura.Research.HarmonicOrbitJets
python3 Yamamura/Research/check_harmonic_orbit_jets.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/orbit-final.json
~~~

The [Python controls](../../Yamamura/Research/check_harmonic_orbit_jets.py)
use CPython 3.12.16 and the standard library. For each $1\le n\le160$
and prime $p\le n$ they check the cleared coefficients and differential
identity, 3,373 pairs including 597 with $a>1$.

A separate exclusion illustrates (3) at a 192-bit third-quarter
degree. The integers below are given exactly.
$$
\begin{aligned}
 q&=71305346262837903920837165057,\\
 f&=4250129834582680697491,\\
 p&=837413666117111792611851029995513057.
\end{aligned}
$$
The script proves primality by Lucas certificates with trial division
at the leaves, $q-1=2^{24} f$, $f=\operatorname{ord}_q(p)$ and
$q^{2/3}<f<q^{3/4}$. For $n=q^2$, $d=q$, $a=1$, the inequality
$f<j=6071613840789832357622$ passes. Take $F=f$, $M=16777217$, $U=2$.
The minimum of $|uq-vj|$ over $1\le u<32$ and all integral $v$ is
$106639639787873718809$, at $(u,v)=(5,58720258)$.
It exceeds $896M^2U=504403218395039488$, so $p\nmid R_q(q^2)$ by (3).
This computation excludes a candidate prime without expanding the
resultant. It does not assert that $q$ belongs to the residual set.

The first open arithmetic question for this approach is whether common
odd valuations in (7) and above the degree can account for the entire
squarefree part. A bound on that intersection alone would still leave
the case of two individually square factors for a prime root.

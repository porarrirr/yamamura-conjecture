# Exact tensor cuts for the collision-prime support

Scope: [issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7659011669);
[bounded anchor audit #846](https://github.com/porarrirr/yamamura-conjecture/pull/846)
and [global sign compression #847](https://github.com/porarrirr/yamamura-conjecture/pull/847).
The remaining target is simultaneous local squareness at every odd collision
prime and the required pair of sign products. A bounded match is not an
all-prime match. The aim here is to replace a prime bound by exact conductor
cuts without factoring the full resultant.

## Integral tensor reduction and the projected closing product

Write $d=\prod_i D_i$, with $D_i=q_i^{a_i}$ pairwise coprime, and let
$e_i\bmod d$ be the CRT idempotent for $D_i$. For $Y_i=\zeta_d^{e_i}$,
the map
\[
\bigotimes_i\mathbb Z[Y_i]/(\Phi_{D_i}(Y_i))
\longrightarrow \mathbb Z[\zeta_d]
\]
is surjective since $\prod_iY_i=\zeta_d$, and both sides are free
of the same rank $\prod_i\phi(D_i)$. Thus it is an isomorphism.
In cyclic coordinates the exponent $j$ is represented by the tuple
$(j\bmod D_i)_i$. The exact axis elimination is to subtract the
coefficient at $\phi(D_i)+t$ from each entry at $kD_i/q_i+t$,
$0\le k<q_i-1$, for $0\le t<D_i/q_i$. This follows by multiplying
$\Phi_{D_i}(Y_i)=1+Y_i^{D_i/q_i}+\cdots+Y_i^{(q_i-1)D_i/q_i}$ by
$Y_i^t$. Galois translates permute the cyclic exponents before applying
this same reduction.

For a relative norm from conductor $d$ to $m=d/q$, form two products
of disjoint, consecutive parts of the cyclic relative Galois orbit. Their
closing product is invariant. For wild $q^2\mid d$, the generator is
$1+m\bmod d$ of order $q$ for odd $q$; for tame $q\parallel d$,
use a primitive root mod $q$ congruent to $1\bmod m$, of order
$q-1$. Let $Y=X^q$. Write the last two products in $q$ sections
$X^iP_i(Y)$ and $X^jQ_j(Y)$ in the cyclic ring. Their raw section
$C_r$ is the sum over $i+j\equiv r\pmod q$, with factor $Y$
exactly if $i+j\ge q$, reduced modulo $Y^m-1$.

* Wild: keep $C_0$. Reduction in the wild axis never changes a residue
  modulo $q$ since $q\mid m$, and the lower integral basis embeds into
  precisely those canonical exponents divisible by $q$. All other axes
  also preserve the sections. Therefore reduction of $C_0$ in the lower
  tensor suffices.
* Tame: let $k=(q-1)m^{-1}\pmod q$ with $0\le k<q$, and
  $h=(km-(q-1))/q$. For each exponent $qj$ the omitted coordinate with
  matching surviving axes is $qj+km=q(j+h)+(q-1)\pmod d$. Keep
  $C_0-Y^{-h}C_{q-1}$; this performs the omitted-coordinate subtraction
  before reducing the other axes. The invariant product belongs to the
  lower field, and its canonical integral representative along the $q$
  axis is constant. Equivalently, after normalizing to zero at the omitted
  entry, the relative Galois action fixes the coefficient at zero and
  forces all nonzero entries to vanish.

This projection computes only the closing sections that can survive,
rather than expanding the full product and then deleting coefficients.
It also works with several independent square-zero variables: the
coefficient of each variable in a product is a sum of two products, and
all pairwise products of these variables vanish. In particular, this
computes the constant norm and either or both of the first jets in #847.
No division by the orbit length, rational reconstruction, or assumed
prime factorization enters this calculation. The Lean module checks the
axis-elimination, index and first-derivative identities; the tensor
isomorphism and Galois argument above are not asserted as Lean theorems.

## Smaller-memory wild cubic start

When \(9\mid d\), \(m=d/3\), write \(A=U+XV+X^2W\) over the lower
field, with \(X^3=Y\) and \(\omega=X^m\) a third root of unity. One can
form these three sections directly, without a full representative at
conductor \(d\). The relative norm and its two first jets (weights \(1\)
and \(1-X\)) are
\[
 N=U^3+YV^3+Y^2W^3-3YUVW,\qquad
 J=3(U^2-YVW),\qquad
 K=J-3Y(V^2-UW).
\]
The product identity follows from \(\omega^2+\omega+1=0\); the jets
are the linear coefficients under \(U\mapsto U+T\) and under
\((U,V)\mapsto(U+T,V-T)\). The Lean module proves the cubic identity
over a commutative ring. The cubic path is compared with the generic
projection in the small controls. It addresses a measured failure:
the generic 256 MiB block-cap attempt at the top \(d=53361\) was killed
before it produced its first relative checkpoint. The new lower-field
start runs with a smaller block cap; completion of the top cut is not a
claim of this note.

## Exact support cut and present scope

Set $L=\operatorname{lcm}(1,\dots,n)$, $A=LF_n$. For each $d\mid n$,
$d>1$, let $W_d=\operatorname{Res}(\Phi_d,A)$ and
$J_d=[T]\operatorname{Res}(\Phi_d,A+T)$. At a prime
$p\nmid n$, the factors have disjoint simple roots over
$\overline{\mathbb F}_p$. Exactly one zero of $A$ on a conductor
packet makes $J_d\not\equiv0\pmod p$, since its contribution is the
product of all nonzero values; at least two make both $W_d$ and $J_d$
zero. Thus all geometric collision primes not dividing $n$ are the
prime support of
\[
 \left(\prod_{d>1}\gcd(W_d,J_d)\right)
 \left(\prod_{1<d<e}\gcd(W_d,W_e)\right)
\]
after removing the prime divisors of $n$. This statement is valid also
when $p\mid L$, since the polynomial reduced is the integral $A$.
It does not require enumerating primes. A partial conductor cut is exact
for collisions among its own roots, but does not rule out cross terms
with any omitted conductor. Degree primes need the separate ramified test.

For $n=231^2=53361$, the exact cut through $d=847$ gives no internal
prime outside $\{3,7,11\}$; the only nontrivial cross GCD after removing
these three prime divisors of $n$ is $43$, between $d=7$ and $21$.
In particular this part is an **unbounded-in-prime** result, not a
statement that the whole degree has no other collision prime.
The 18 checked conductors are
\(3,7,9,11,21,33,49,63,77,99,121,147,231,363,441,539,693,847\).
The \(d=847\) integers have bit lengths 50,802,491 and 50,725,527 and
unsigned big-endian SHA-256 digests
\`241f8c35a0b7618e824a9041beea867938ab8a2a8c2257432afeb3e6cfaf13d7\`
and \`0f01812cfe0404f46580e4a6555956e2ecf235dc9efbe6ca8a3fe94947cccadd\`,
respectively.
At $n=231^2,237^2$ another, disjoint check screens all 2,257 eligible
pairs $10^5<p\le10^8$, $p^2=1\bmod n$, finding no geometric
collision (1,647 and 610 pairs respectively). In the same interval the
3,703 pairs for which the order of \(p\bmod n\) is exactly 3 or 5 also
have no collision (2,454 and 1,249 respectively). The known angular unit
witnesses at the noncollision primes 7 and 11 are not used to infer
anything about colliders outside these cuts.

## Reproduction

From the repository root (tested on Python 3.12.16, Python-FLINT 0.9.0, SymPy 1.14.0):
```sh
python3 Yamamura/Research/check_tensor_cyclotomic_collision_cuts.py
python3 Yamamura/Research/check_tensor_cyclotomic_collision_cuts.py --audit-231-through 847
python3 Yamamura/Research/check_tensor_cyclotomic_collision_cuts.py --involution-bank 100000000
python3 Yamamura/Research/check_tensor_cyclotomic_collision_cuts.py --odd-order-bank 100000000
```
The first command compares axis reduction, multiplication, and both
first jets on 15 prime-power and mixed conductors with direct integer
resultants and exact finite differences. The audit additionally checks
each norm and first jet modulo three machine primes with independent
finite-field resultants and traces of \(A^{-1}\) computed from
Ramanujan sums (the jet check is skipped at a vanishing norm, and at
least two unit-norm comparisons are required). Use `--store DIR` to keep packet
outputs; `--packet-231 d --store DIR` adds an isolated packet and
`--join-231 DIR` reports internal and cross GCDs and explicitly lists
missing conductors. The expensive top-conductor run is
`--top-231 --cubic-first --checkpoint PATH` (optionally
`TENSOR_BLOCK_BYTES=33554432`);
resume a completed relative step with `--top-231 --resume PATH --checkpoint PATH`.
Its results are not assumed here. The exact all-conductor union, including
above-degree colliders, and the resulting all-site local-and-sign question
remain open for the anchor. In particular, the eight conductors
\(1089,1617,2541,4851,5929,7623,17787,53361\) are not included in the
complete cut above. If the final odd collision set is exactly
\(\{3,11,43\}\), #846 gives a counterexample to the proposed simultaneous
exclusion, **not** a counterexample to the Yamamura conjecture. A new
collider only excludes the configuration if its local square class or
its effect on the pair of sign products actually fails.

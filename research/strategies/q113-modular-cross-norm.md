# Private actual harmonic support at 113²

Scope: [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7646897600), target/exploration. Mathematical research, not an endpoint. The all-prime lower splitting premise is the actual CM inversion and order-seven moment calculation of [#723](https://github.com/porarrirr/yamamura-conjecture/pull/723); the change here is the explicit private prime, the residual screen after removing it, and a modular relative-resultant cross test. Credit [#717](https://github.com/porarrirr/yamamura-conjecture/pull/717) for the prior p=227 witness and [#694](https://github.com/porarrirr/yamamura-conjecture/pull/694) for screened Jacobi rank.

Let q=113 and n=q². This lies in strict Q3: 12288 ≤ 12769 < 14336.
Use A=L F_n, where L=lcm(1,…,n). Replace the term L X^n/n
by L/n at n-th roots of unity. Define W_j=Res(Φ_j,A).
The monic derivative is (X^n−1)/(X−1), so
`disc(F_n)=n L^{1−n} W_q W_(q²)` here. The prefactor is a rational
square; below-degree primes in L change valuations by even integers.

## Completed exact certificates

* The complete vector of positive-depth rational primes at or below n in
  W_q is (227), with valuation one; W_(q²) has no such primes. This is
  checked by ordinary polynomial gcds **and** sparse Frobenius reductions.
  For p≠q, set e to the largest p-power ≤n. Reducing A modulo p amounts,
  up to a nonzero scalar, to the Frobenius substitution X↦X^e in
  `sum_(j=1)^floor(n/e) X^j/j`. This substitution permutes each
  squarefree conductor root set. At q the reduction is constant nonzero.
* The prime **8878411** (>n) gives the full critical gcd X+1677250 over
  F_p, so the only singular root is 7201161, of order q. Its Hensel lift
  modulo p² is 22263803612324, and the exact A value there is
  61045423688865 = p·6875715, nonzero modulo p². All other factors
  of the critical polynomial are units in the resultant. Thus the
  **rational discriminant has valuation exactly one** here, with no upper
  cancellation. At p=227 the residue 136 lifts to 24198, giving
  `A(24198)/227 ≡ 176 mod 227` in the L-cleared normalization.
* Remove 227 and 8878411 from W_q. For
  `R=(W_q/(227·8878411), W_(q²))`, ordinary modular resultants give
  `R=(8642,8534) mod 12781` and `R=(3292,8043) mod 12791`.
  Their respective nonsquare bits are (0,1) and (1,0).
  These two rows have rank two. Some prime >n other than 8878411
  is odd in the full discriminant; at least two distinct additional
  primes are odd in one or both individual packets, not necessarily both
  odd in the full product. A column is one rational prime and gives both
  packet parity bits; a single column cannot span both detector rows.
* The exact lower W_q has 2,065,898 bits. The progression sieve and batch
  gcds over all 454035 split primes (p≡1 mod 113) through 10⁹ give only
  (227,1) and (8878411,1). All prime divisors of W_q split by #723.
  The remaining lower norm is nonsquare modulo 12791, so there is an
  odd lower prime >10⁹. This use of #723 and the sieve alone gives no
  information about its upper depth. Because the only lower primes
through 10⁹ are both certified upper units, there is no common
prime at or below that bound.

## Modular cross test

For any odd prime q, take `X=ζ_(q²)` and `Y=X^q`. Put
`σ(X)=X^(1+q)`, h=(q−1)/2, and `B=product_(j=0)^(h−1) σ^j A`.
Then
`N_(Q(X)/Q(Y))(A)= B · σ^h(B · σ^h A)`.
Regard the factors as q rows indexed by powers X^i, with coefficients
in the Y algebra. For the zero row of the product only (i,q−i) are
needed, with one carry Y if i≠0. The other rows vanish in the relative
norm because 1,X,…,X^(q−1) is a basis over Q(Y) and the product is
fixed by σ. Write D for that row reduced by Φ_q.
The upper integer norm is Res(Φ_q,D) by norm transitivity. To determine
its gcd with the actual lower norm it suffices to work modulo W_q,
including its entire prime powers, not merely modulo sampled primes.

A polynomial Euclidean step `f=t g+r`, with unit leading coefficient
of g and nonzero r, gives
`Res(f,g)=(-1)^(deg f deg g) lc(g)^(deg f−deg r) Res(g,r)`.
Modulo a composite integer the identity applies with the recorded
degrees: division only by units; equivalently scale g to monic and use
resultant invariance on adding a multiple of g. For the three unrelated
prime controls, compare the relative-row resultant to the full upper
Sylvester resultant. A nonunit division is a blocked Euclidean
certificate, not evidence of a collision. The code does not claim a
unit gcd until it computes one. The first high-block computation exited 137 before
producing a carry row. No certificate follows from that resource failure;
the separate successful exact replay below gave the full cross result.
The optional division-free orbit fallback computes the same residue when
a composite-ring Euclidean pivot is not a unit.

## The lower packet has a singleton at every prime

In the lower algebra put `W=W_q` and
`B=product_(τ≠1) τ(A)`, so `A B=W` modulo Φ_q. The actual integer
coefficients of B have gcd 1 with W. Equivalently A⁻¹ has least common
denominator W. In the finite ring
`R=Z[X]/(Φ_q,A)` the additive order of 1 is precisely that least
denominator: H·1=0 if and only if H A⁻¹ belongs to Z[X]/Φ_q.
The determinant gives |R|=W. Thus the map Z/W→R sending 1 to 1 is
an isomorphism, not merely a cardinality statement. Reducing modulo
any prime divisor of W shows the lower gcd in F_p[X] has degree one.
In particular lower-layer recurrence at two distinct primitive roots
cannot explain any even depth here. This gives a separate exact lower
splitting certificate, without using the projection or sieve of #723.
The official exact orbit/anchor replay took 38.63 s. The 2,065,898-bit
modulus and unit coefficient at index zero give a root congruent to
8529 modulo 12791.

The ring isomorphism produces one actual lower root x modulo W. The
upper polynomial D need not vanish at this same lower place under p:
every phase x^k, k=1,...,q−1 must be checked. All pairwise root
differences are units modulo W, so the actual cross gcd can be
computed without a second large resultant. A cyclic Bluestein
convolution determines D(x^k) in every phase up to a unit:
\[
x^{-k^2/2} D(x^k)=\sum_j D_j x^{j^2/2} x^{-(k-j)^2/2}.
\]
Here 1/2 is the integer inverse of 2 modulo q, not an inverse
of 2 in Z/W. The right side is ordinary cyclic convolution.
Testing k and its inversion or quadratic labels separately does not
certify all phases. The small q=7 direct norm test passes, as does a
composite toy modulus with unequal nontrivial gcds at two phases.
The separate exact q=113 upper row now validates all 112 phases, as detailed below.

There is now an actual all-prime exclusion for the two phases
k=1 and k=−1. In the quotient `T=(Z/W)[X]/(X^q−x)`, use
`A(X) A(X^(-1))`. Under X↦xX the q conjugates act on T; their product
is the scalar norm of the bundle. For every p|W, x has exact order q
and the q roots of X^q−x in a splitting field are distinct. Taking
X^(-1) transports them to the entire X^q−x^(-1) fibre. A unit scalar
norm therefore excludes common support at **both** phases, including
at every prime above 10⁹. The exact gcd with W is 1 for q=113, in
294.749 s after assembling the verified anchor. q=7 gives the same
check against its independent full integer upper resultant. The
remaining 110 phase labels are not certified by this bundle.

## Independent root certificate and memory-bounded carry

The independent verifier takes W and R and recomputes only W as the
integer lower resultant and the two congruences A(R)=Φ_q(R)=0 mod W.
Evaluation at R defines a surjection from Z[X]/(Φ_q,A) onto Z/W because
constants map onto the target. The source has W elements by the lower
determinant. Thus the evaluation is an isomorphism, without using the
adjugate search or its cyclotomic orbit helper. The actual q=113 replay
passes, in addition to the direct q=7 control.

The separated carry code computes the first h=(q−1)/2 conjugate product
B in one process, then saves it in a compact signed-coefficient binary
file and exits. A new process forms C₀=B·σ^h(A). For each residue j of
the X exponent modulo q, multiply the Y-row B_j by the Y-row C₀_{−j}.
Apply the shift Y^(1−hj) for j≠0 (zero shift for j=0), then sum cyclically.
Indeed σ fixes Y and multiplies row i by Y^i; the additional Y is the
ordinary carry from X^j X^(q−j). Avoiding a full-size copy of σ^h(C₀)
reduces the memory peak. The direct q=7 upper row matches byte-for-byte
with this separated computation, including a small native-height slab
control. At q=113 the first half completed and was saved in 1,634,208,147
bytes from the live exact checkpoint (338.047 s to form; peak
7,417,564 KiB). The first two high runs exited 137 before a carry row;
the successful result uses the completed carry and phase replay, not the intermediate half.

A fresh actual carry can be independently checked across *every* phase
modulo three unrelated split primes by using the full n-point evaluation
of A and multiplying each wild block. The exact rational gcd is
recovered from the product of the q−1 individual gcds, truncated at W:
for each prime, truncating the individual exponents before adding does
not change the sum truncated at the same cap. Thus one need not assume
all individual gcds are 1 to interpret the final rational cross value.

## Completed 113² all-phase and odd-support checks

The separate complementary multiplication and contraction finishes the
actual relative row D (58,361,801-byte canonical hexadecimal file;
SHA-256 `c2ac59a2bde130f3df61c312a4e45080a118ea96840d6807a43bfb10d48f6f4e`).
The fresh carry process took 1,222.262 s, peak 6,905,416 KiB RSS; the
prior saved-half stage is described above. The file is regenerated by
the published commands, not relied upon as an external oracle.

Independent whole-grid arithmetic at 127691, 306457 and 740603
matches **every** relative phase of the exact carry. The separate
aggregate path evaluates its 112 phases over the actual lower
residue ring; every phase gcd is 1 and their product gcd is **1**.
Thus `gcd(W_q,W_(q²))=1`: no rational prime contributes to both
layers at this degree, at any depth. The product path independently
reproduces the individual path in 37.802 s. The lower residual
after 227 and 8878411 still has 2,065,867 bits and the nonsquare residue
3292 modulo 12791.

To see the size of both private witnesses, use the all-prime lower
sieve above. For the upper odd sector at p>n, residue degree is
`ord_(q²)(p)`. An even residue degree gives even rational norm
valuation. For odd degree only orders 1 and 7 can matter: if order
increases by q from the q level to the q² level, the actual
no-relative-growth harmonic argument (#660, also written in #731)
excludes an upper root. In detail, one zero would give all q roots
in a fibre by relative Frobenius. The q−1 rows of the remainder
would then force the numerator of
`sum_(j=0)^(q−1) y^j/(r+qj)` to vanish at r=1,…,q−1.
Its degree is at most q−2 because `sum_j y^j=0`; its numerator at
zero is nonzero. The denominators here are units because p>n.

The completed exact modular product-tree batch finds no upper
positive contact in **28,241** possible primes through 10⁹, with
per-class counts 4011, 4012, 4085, 4025, 4045, 4026, 4037 in the
seven lifted residues 1, 129, 1497, 1578, 3872, 6434, 12027
(59.774 s). Reduction of D checks these contacts at the actual
relative norm. The prior complete below-degree verifier covers p≤n.
This odd-support gate does not rule out even-order positive support.

The two exact residue rows above show that each residual packet is
nonsquare. Disjoint rational support and the two independent cutoffs
therefore prove **two distinct primes >10⁹ of odd valuation in the
full discriminant**, one in each packet, without locating either
prime. This is a finite actual-degree result, not a proof for
arbitrary prescribed q.

## Replay

Python 3.12.16, python-flint 0.9.0 and SymPy 1.14.0.

```sh
python3 Yamamura/Research/check_q113_private.py --lower-sieve 1000000000
git fetch origin 5548c68e8543ab396a3666d4a6a2a6a2fdbace30
git show 5548c68e8543ab396a3666d4a6a2a6a2fdbace30:Yamamura/Research/check_exact_upper_primitive.py > /tmp/q113-pr723.py
python3 Yamamura/Research/check_q113_modular_cross.py --base /tmp/q113-pr723.py --q 7
python3 Yamamura/Research/check_q113_lower_anchor.py --base /tmp/q113-pr723.py --phase=1 --phase=-1 --certificate /tmp/q113-lower-root.hex
python3 Yamamura/Research/check_q113_lower_anchor.py --verify-certificate /tmp/q113-lower-root.hex
python3 Yamamura/Research/check_q113_streamed_carry.py --stage half --checkpoints .lake/q113-resume --half .lake/q113-half.bin
python3 Yamamura/Research/check_q113_streamed_carry.py --stage carry --threads 1 --block 1792 --half .lake/q113-half.bin --row .lake/q113-separated-wild.hex
python3 Yamamura/Research/check_q113_lower_anchor.py --base /tmp/q113-pr723.py --row .lake/q113-separated-wild.hex
python3 Yamamura/Research/check_q113_upper_odd_batch.py --row .lake/q113-separated-wild.hex
python3 Yamamura/Research/check_q113_modular_cross.py --base /tmp/q113-pr723.py --row .lake/q113-wild.hex
python3 Yamamura/Research/check_q113_lower_anchor.py --base /tmp/q113-pr723.py --row .lake/q113-wild.hex
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The helper's blob SHA is enforced. Use a fresh row path for an independent
full replay. The small q=7 replay agrees exactly with the full integer
upper resultant. The Lean module checks the modular Bézout step, the
monic resultant unit implication, the concrete primality, the four
quadratic character powers, and the actual denominator-inverted Horner
evaluation at the displayed lift: 28219203671277 = 8878411·3178407.
All 12769 modular inverses are checked through 49 blocks of 256 and a
final block of 225. The full critical gcd, norm residues, sieve and
number-field linkage are written proof and Python/FLINT, not kernel-
computed claims. The exact Python main certificate (including the sieve
to 10⁹) took 66.408 s; eight repository unit tests and the Lean 4.36
ordinary verifier (4202 jobs, both kernel replays) passed.

First unresolved point: determine what actual harmonic condition universally
excludes shared odd support or forces a private odd valuation, rather than
evaluating any fixed q. The absence of cross support at 113² does not
imply singleton support in its upper packet.

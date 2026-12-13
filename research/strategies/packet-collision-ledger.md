# Packet-wise collision and sign ledger

[Issue #1 scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7660927947).
Combines the geometric packet criterion of [#848](https://github.com/porarrirr/yamamura-conjecture/pull/848)
with the two singleton-jet signs of [#847](https://github.com/porarrirr/yamamura-conjecture/pull/847).
This is exact arithmetic for the actual harmonic weights; it does not predict
the outcome for every strict-third-quartile degree.

## Support and incremental composition

Set $A=\operatorname{lcm}(1,\ldots,n)F_n$. For each included conductor
$d_i>1$ dividing $n$, write $W_i=\operatorname{Res}(\Phi_{d_i},A)>0$
and let $J_i,J'_i$ be the first jets in directions $1,1-X$.
At odd $p\nmid n$ the roots in the packets are disjoint and separable.
If $p\mid W_i$, the nonvanishing of $J_i$ detects a unique zero.
The other direction does not vanish at any of these roots. This
discussion assumes $W_i\ne0$ and uses the positive norm, as in the data.

Let $D_i$ be the full factor of $W_i$ supported on $2n$ and $M_i=W_i/D_i$.
The internal and cross carriers for packet $i$ are
$$ I_i=\gcd(M_i,J_i),\qquad X_i=\gcd(M_i,\prod_{j\ne i}M_j). $$
The prime support of $I_iX_i$ consists of precisely the primes dividing
this packet that have at least two geometric zeros in the union of
the included packets. No multiplicity of a root of $A$ is counted twice.
Let $C_i$ be the full divisor of $M_i$ supported on $I_iX_i$ and $U_i=M_i/C_i$.
The $U_i$ are pairwise coprime, odd, and coprime to every $D_j C_j$.
Saturate by starting with $\gcd(M_i,I_iX_i)$ and iterating
$x\mapsto\gcd(M_i,x^2)$. This doubles supported exponents until stability.

A remainder tree avoids one exclusion product per packet or one cross gcd
per pair: for $P=\prod_i M_i$,
$$ X_i=\gcd(M_i,(P\bmod M_i^2)/M_i). $$
Each remainder passes from the squared parent modulus to the squared child.
The division is exact even with repeated prime factors. A newly added packet
can change an old singleton into a collision; incomplete data cannot freeze
singleton supports. Exact checks for included pairs, however, stay valid.
To extend a previously certified prefix with product $P$, it suffices to
test $\gcd(M_{\rm new},P)$ and the new internal gcd. If both are 1, the
new complete prefix has the old collision support, and the only
checkpoint needed for its next support extension is $PM_{\rm new}$.
If not 1, the resulting gcd carries the primes requiring local tests.

## Both signs without the assembled jets

At a prime of $U_i$, $W_i$ vanishes and all other $W_j$ are units.
The product rule gives
$$ J\equiv J_i\prod_{j\ne i}W_j\pmod p,\qquad
   J'\equiv J'_i\prod_{j\ne i}W_j\pmod p. $$
This suffices for Jacobi symbols at any depth. Put $B_i=D_i C_i$,
$V=\prod_i B_i$, and $e=\#\{i:U_i\equiv3\bmod4\}$.
Pairing the two cross-singleton symbols by quadratic reciprocity gives
$$ T=(-1)^{\binom e2}\prod_i\prod_{j\ne i}(B_j/U_i)
    =(-1)^{\binom e2}\prod_i (V/U_i)(B_i/U_i). $$
The own symbol is its own inverse. Compute $V\bmod U_i$ with a remainder
tree; $V$ contains no singleton factors. The two singleton symbols of
the assembled polynomial and their product are exactly
$$ S_0=T\prod_i(J_i/U_i),\qquad S_1=T\prod_i(J'_i/U_i),\qquad
    S_0 S_1=\prod_i(J_iJ'_i/U_i). $$
The ratio needs no cross-character values, only their support. If
$\prod_i C_i$ is square, one can replace $V$ in $T$ by $D=\prod_i D_i$.
This shortcut must not be applied on the strength of a low-prime census.

## Replacing the twisted jet by a singleton root certificate

For every $p\mid U_i$, the unique zero has a simple cyclotomic root in
$\mathbb F_p$ with a unique lift $\tilde z_p$ to $\mathbb Z_p$.
The other values are units, so $v_p(W_i)=v_p(A(\tilde z_p))$.
CRT gives a unique $Z_i\bmod U_i$ with $\Phi_{d_i}(Z_i)=A(Z_i)=0$.
A common root certificate reduces to the unique contact at every $p\mid U_i$.
In the first jet only the replaced contact value survives, so
$J'_i/J_i=1-Z_i$ modulo those primes, giving
$$ S_0S_1=\prod_i\left(\frac{1-Z_i}{U_i}\right). $$
Thus a root certificate replaces $J'_i$. In fact the ideal generated
by $A,\Phi_{d_i}$ in $(\mathbb Z/U_i)[X]$ is $(X-Z_i)$: dividing both
by the monic linear factor, the other cyclotomic factor and the quotient
of $A$ have no common root in any residue field. Their resultant is
therefore a unit, giving a Bézout combination. The replay tests this
root-based ratio by evaluating both polynomials modulo the entire
unfactored singleton divisor. It generates the candidate root from
the weighted jets as in [#849](https://github.com/porarrirr/yamamura-conjecture/pull/849);
it does not claim a faster universal root-finding algorithm.

For the **complete** strict-Q3 odd-square ledger, [#847](https://github.com/porarrirr/yamamura-conjecture/pull/847)
identifies the odd collision products as $(-S_0,S_1)$, including degree
primes under that work's local hypotheses. So a negative ratio excludes the
simultaneous scenario immediately. If positive, test one individual symbol
as well. For tame local squares, $\prod_i C_i$ must be square, and the
residual congruence of #847 uses $\prod_i D_i U_i\bmod B$ for any carrier
$B$ of the complete tame collision support. Compute this residue packet by
packet. Degree-prime local squares are separate. None of these identities
allows a proper subset to act as the full ledger.

## Verification

Use Python 3.12.16, Python-FLINT 0.9.0 / FLINT 3.6.0, and SymPy 1.14.0.
Fetch the pinned commit from the repository if it is not already in the clone.
The helper content hash is checked before import.

    git show 623363f23b00f41cfdc1ba65fb51883cb81a3daa:Yamamura/Research/check_tensor_cyclotomic_collision_cuts.py >/tmp/tensor.py
    python3 Yamamura/Research/check_packet_collision_ledger.py /tmp/tensor.py

240 deterministic controls compare the remainder tree with direct products,
and compare both Jacobi symbols with the direct assembled jets. Five
complete harmonic norms and both jets at degrees 9,25,49,81,225 provide
polynomial controls: each residue is checked using a resultant and trace
of an inverse over a finite field. Their respective singleton pairs are
$(+,-),(-,-),(-,+),(-,+),(-,+)$. These are not complete signs at 231²,
and the strict-Q3 reciprocity formula is not used outside that quartile.
At 25 the collision part is precisely 31², but the residual product is
15 mod 31, a nonsquare. Even collision norm and positive ratio do not
imply local squares.

Lean checks the batch-gcd identity, the surviving jet term over general
commutative rings, cancellation of the common ratio factor, and the
Jacobi reciprocity product for a pair of singleton divisors. The remaining
global reciprocity assembly and geometric support arguments are written proofs.


## Actual unbounded-prime cut at $n=231^2$

Starting with the 18 conductors through 847 from #848, the four new packets
1089, 1617, 2541 and 4851 each have internal gcd 1 and cross gcd 1 against the full
prime-to-$2n$ product of the preceding packets. This is stronger than their
previous order-three cross checks (#849/#853). The prefix product for the
first extension has 190,893,774 bits. Both internal and cross tests are
ordinary exact gcds on the unfactored integers. The complete **22-packet**
union therefore has tame collision support exactly $\{43\}$; it is the
old order-7/order-21 cross case. This statement has no bound on the prime.
It is not an exclusion of the four omitted conductors
5929, 7623, 17787, and 53361.

| New conductor | Bits of $W_i$ | Bits of $J_i$ | SHA-256 of unsigned big-endian $W_i$ |
|---|---:|---:|---|
| 1089 | 50,802,491 | 50,725,527 | aeb66d33e17dab2f5e13257ddda9eb96392a91e0fd1256e9de69abcb7846a67f |
| 1617 | 64,657,715 | 64,580,751 | cad0a398f334f27f2826d9bf2fe73e704e9d0e307a7da7ae8f6138a811dde65c |
| 2541 | 101,604,981 | 101,528,017 | a084a6d3d0edb52d16f1d4479d3f60f8645b661113392dda0ae37c6ad84afcc2 |
| 4851 | 193,973,144 | 193,896,182 | 1db9e1ea8418ed4c3d63c3f56924df10bba20e875c3743d6313c8888fea23c3e |

The SHA-256 digests for the unsigned big-endian magnitudes of the first jets are
b07469ad54257ec366209a223e2c6341d0f17b1a23b9ee30fb4c236f3e9e1b54,
4456658295ce3923f4c46a4f610813add062bd3c57392230588b5739f7e11d92,
b0717cc79c34a5290f79e3982e6d29b0574767b426a6777ecdb3cb2c298e1917, and
b602563be5c27b353c01b67aa0ab24b548439efc17627e51d4a75a926d4466b5.
A complete independent batch join passed through 1617 (158.943 s under
contention); adding 2541 took 52.873 s for the internal and rolling
cross gcds with modular controls. The 2541 relative norm itself took
373.368 s under contention, not an isolated speed benchmark. For 4851
the exact internal gcd and the cross gcd against the entire 407,958,959-bit
21-packet product both equal 1 (111.575 s including modular checks).
Independent modular controls compare resultant and first jet for every
included packet. Fresh replay (reuses exact per-packet checkpoints
on a second run):

    TENSOR_BLOCK_BYTES=33554432 python3 Yamamura/Research/check_packet_collision_ledger.py \
      /tmp/tensor.py --records /tmp/records-231 --through 4851 --replay --seal-through 847

The complete unresolved claim is whether the omitted packets have any
further collision with one another, internally, or with this certified
prefix. If there are no further odd collision places at the actual degree,
the local tests and signs at $\{3,11,43\}$ from
[#846](https://github.com/porarrirr/yamamura-conjecture/pull/846)
would contradict the proposed simultaneous *exclusion*, not the Yamamura
conjecture. If there are further places, their local square classes and
both signs must be tested before drawing a conclusion.



For a known exact prefix, add `--extension-only --seal-through 1617` with
a larger `--through` (or use `--seal-through 2541` for the established 21 packets). The checker marks its reliance on that prefix and
checks each new internal gcd and its cross gcd against the total prior
product. Omit `--extension-only` for an independent batch check.
With `--replay --checkpoints /tmp/checkpoints-231`, each completed
relative step is written atomically. A conductor divisible by 9 starts
with the exact cubic section descent; the next run can resume a
completed step. Replays at 9 and 25 test this checkpoint path and
reopening the saved last step against the direct packet results.


### Independent terminal verification for 4851

The ascending descent sequence is 3,3,7,7,11; the first step is the
wild cubic. Use `--ascending --checkpoints DIR` with `--replay` to
request this ordering. The same checkpoints through 11 were checked
by two separately run ascents with different block caps. The last absolute norm and jet
were computed in two ways: the original Galois descent with a
16 MiB block cap and one FLINT thread, and a determinant on the
real degree-five subfield using fraction-free first-order elimination.
Both pairs match exactly and pass the independent machine-prime
controls. These runs took 142.476 s / 2,041,008 KiB and 137.945 s /
1,529,164 KiB respectively under contention. A concurrent 128 MiB,
two-thread original final step exited 137; this was a resource
failure, not a nonzero gcd or an unverified arithmetic substitute.

For the second route pair (A) with its image under (Xmapsto X^{-1}),
and differentiate that product before taking the real norm. With
(T=X+X^{-1}), the symmetric monomials satisfy (S_0=2,S_1=T)
and (S_{j+1}=TS_j-S_{j-1}); the real prime conductor (q) has
monic defining polynomial (1+sum_{j=1}^{(q-1)/2}S_j).
Thus the terminal multiplication matrix is half size. In an exact
Bareiss update (v=(a m-b c)/d), its first coefficient is
((a m'+a'm-b'c-bc'-d'v)/d); both integer divisions are checked.
Eighty small exact comparisons to the original norm/jet precede any
large optional replay.

    python3 Yamamura/Research/check_prime_terminal_norm_jet.py /tmp/tensor.py \
      --relative /tmp/relative-4851-at-11.tensor --conductor 4851

The relative input comes from the above ascending descent at conductor
11, not the original harmonic polynomial folded straight to order 11.

### Nonconsecutive exact extension: 7623 (23 of 26 packets)

At the same degree, the order-7623 packet is disjoint from every earlier
packet in the 22-element sealed cut, and has no internal tame collision.
The exact prime-to-`2n` GCDs are

    GCD(M_7623, J_7623) = 1
    GCD(M_7623, P_22)   = 1,   P_22 has 601,932,103 bits.

The augmented product $P_{23}=P_{22}M_{7623}$ has 906,747,043 bits.
This certifies all odd primes prime to $n$ **on this 23-packet union**;
the only collision remains 43 (orders 7 and 21). The unresolved packets
are now 5929, 17787 and 53361, including all their cross contacts.
The proposed simultaneous local-square and two-sign exclusion is not yet
proved or refuted.

| Quantity | Bits | SHA-256, unsigned big-endian magnitude |
|---|---:|---|
| Norm W_7623 | 304,814,941 | a7ee6fed6688c72116155ad2cb8509dfee1904ad30af763d3579a315db11c940 |
| Constant-direction jet J_7623 | 304,737,979 | 66aa95031ec703b56674865f10b7693500f8a3365b0beb407f89f74ad16ee9db |

The relative conductor-11 input passes direct finite-field tests at
998244353, 1000000007 and 1000000009 by multiplying the 396 translates
fixing the exact embedded conductor-11 root. This method uses neither
the tensor encoding nor the projected closing product. It tests both
the norm and first jet; it is a modular replay control, not a substitute
for the integral computation. The real degree-five terminal determinant
and first jet took 212.220 s with peak 2,304,140 KiB. The ordinary
norm/jet controls also passed on the absolute integers. Two independent
rolling-cut replays on the integers confirmed the GCDs, one taking
191.733 s including the product update. The pending large conductor
17787 already has a verified relative reduction to 5929, but no absolute
support claim is made for it.

`--extension-packets` appends explicit distinct conductors to the sealed
prefix in the listed order. This permits finishing 7623 before 5929
without silently claiming 5929. In extension-only mode the support test
can use one GCD: for positive $M$, a prime dividing $M$ divides
$(J\bmod M)(P\bmod M)\bmod M$ exactly when it divides $J$ or $P$.
The checker splits into separate GCDs if that union carrier is nontrivial.

    python3 Yamamura/Research/check_packet_collision_ledger.py /tmp/tensor.py \
      --records /tmp/records-231 --through 7623 --seal-through 4851 \
      --extension-only --extension-packets 7623

    python3 Yamamura/Research/check_packet_collision_ledger.py /tmp/tensor.py \
      --validate-relative 7623 /tmp/relative-7623-at-11.tensor

The earlier Lean logic is unchanged. The clean reconstructed pinned tree
passed `lake exe cache get`, 8 unit tests, and `python3 scripts/verify.py`
(Lean/Mathlib 4.36.0, 5910 build jobs, both project kernel replays). The
large integer arithmetic is exact Python/FLINT, not a Lean theorem.

[Scope for this extension](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7661866231).

### Kernel-checked product carrier

`gcd_product_residue` moves the two remainders outside the exact gcd.
`union_gcd_criterion` proves equivalence of the single gcd-one test
with both gcd-one tests, including the zero-input boundary cases.
Moreover, `prime_dvd_union_gcd` proves that for each natural prime the
new carrier is divisible by it if and only if it divides the new
packet and at least one of the jet or the preceding product.
These are exact statements in Lean, not probabilistic checks.
When starting from a signed jet, its sign does not affect the support.
Lean/Mathlib 4.36.0, fresh reconstructed checkout: cache, eight unit
tests, 5910 build jobs and both module replays pass.
The certificate values themselves are still computed by exact FLINT.
The remaining conductor cuts are not implied by these lemmas.

### Exact local checks for a newly isolated large tame prime

The absolute GCD cut can return a prime above a machine word. The local
replay uses arbitrary-size FLINT residue rings, accepts a certified odd
prime not dividing the degree, and computes the geometric contacts as
the gcd with the full nonidentity stationary polynomial. At precision
`k`, for a monic lift of a degree-`f` irreducible contact factor, the
residue class of the variable raised to `p^(f*(k-1))` is its
Teichmüller lift. Both its Frobenius equation and its root-of-unity
equation are checked before evaluating the actual normalized harmonic
polynomial there. Nonzero divided digits give the exact depths and
unit norms; they feed the residue formulas used in #846. A factor that
still vanishes at the precision cap is explicitly unresolved, never
treated as an even depth or a square.

    python3 Yamamura/Research/check_collision_place_arbitrary_prime.py
    python3 Yamamura/Research/check_collision_place_arbitrary_prime.py \
      --degree 53361 --prime 43 --precision 6

The controls reproduce the two actual angular/sign profiles at
`(53361,43)` and `(56169,1423)`. An independent manufactured degree-25
polynomial forces depths (1,3) at the 65-bit prime
18446744073709552501 and is checked against the literal residue-field
root product; it is not a harmonic counterexample.
At an 89-bit prime the actual degree 53361 noncontact case is also
checked. No new prime support at degree 53361 is inferred from these
local replays.

### Checkpointable trace terminal for the largest packets

In the real prime-conductor quotient put \(V=A(X)A(X^{-1})\);
its jet in the prescribed direction is \(J\).  For \(k=(q-1)/2\) set
\(S_i=\operatorname{Tr}(V^i)\) and
\(D_i=i\operatorname{Tr}(V^{i-1}J)\), \(1\le i\le k\).
If \(E_i\) and \(B_i\) are the elementary symmetric coefficients and
their first jets on the \(k\) embeddings, then \(E_0=1,B_0=0\) and
\[
 i E_i=\sum_{j=1}^i(-1)^{j-1}E_{i-j}S_j,\qquad
 i B_i=\sum_{j=1}^i(-1)^{j-1}(B_{i-j}S_j+E_{i-j}D_j).
\]
This follows from the formal logarithmic derivative of the generating
product \(\prod (1+zV_\sigma)\), then applying the product rule. Both
integer divisions by \(i\) are checked. The norm and jet are \(E_k,B_k\).
For \(Y=X+X^{-1}\), the doubled real trace of \(Y^j\) is
\(\sum_h\binom jh c_q(j-2h)\), with \(c_q=q-1\) on multiples of \(q\)
and \(-1\) otherwise, by expanding over the primitive \(q\)th roots.
The mixed trace is a scalar product against this precomputed matrix;
no power of a dual-number multiplication matrix is formed.
The two pairing coefficients at each index, current real power, and
individual trace pairs can be saved and resumed separately. The final
scalar recurrence and exact divisions do not need a large determinant
matrix. This is a lower-working-storage design, not a measured memory
or speed claim on the unfinished largest packets.

    python3 Yamamura/Research/check_real_terminal_newton.py /tmp/tensor.py

Forty exact controls compare with both original tensor descent and
real Bareiss; three restart controls include zero and degenerate jets.
The actual \(n=231^2\), order-11 harmonic value and first jet match both
exactly and match three separate machine-prime controls. This validates
an alternative terminal algorithm, not a completed order-53361 cut.

## Exact extension to 24 of 26 packets

At the actual degree \(231^2=53361\), the order-5929 packet has
a certified union carrier equal to one. With \(P_{23}\) the previous
906,747,043-bit prime-to-\(2n\) product, the exact output is
\[
 \gcd\!\left(M_{5929},
  ((J_{5929}\bmod M_{5929})(P_{23}\bmod M_{5929}))\bmod M_{5929}\right)=1 .
\]
In particular both the internal and the cross gcds are one; this implication
is the kernel-checked `union_gcd_criterion`. The expanded product has
1,262,364,474 bits. Over the **24 included conductors** the only tame
collision prime is still 43, with no limit on the prime.
The only omitted packets are now 17787 and 53361; their internal and
cross contacts are the entire remaining support obligation for this degree.

| Quantity | Bits | SHA-256, unsigned big-endian magnitude |
|---|---:|---|
| Norm W_5929 | 355,617,431 | 8b9f6d945240afaf35d8728efdae11f2f8612f3bc033aaacc3f64f86e7c3a86a |
| First jet J_5929 | 355,540,470 | 36a522fa7c7951cfb5b8646aa83b6e3be04aa64ae1f19568244b0917078a2191 |

The isolated exact descent from the conductor-121 checkpoint to 11 took
11m48.298s with a 128-MiB block cap and one FLINT thread; independent
direct products of 462 translates check both relative entries in each
of three machine-prime fields. The exact degree-five real Bareiss
terminal took 271.011s / peak 2,394,148 KiB, and all three independent
absolute resultant/inverse-trace controls passed. The union gcd and
absolute controls took 128.806s after loading the sealed prefix.

Replay both new packets above the old 22-packet seal, in the certified
order (the second gcd includes 7623):

    python3 Yamamura/Research/check_packet_collision_ledger.py /tmp/tensor.py \
      --records /tmp/records-231 --through 7623 --seal-through 4851 \
      --extension-only --extension-packets 7623 5929

The large values are exact Python/FLINT; the number-field arithmetic is
not formalized by the support lemma. Neither a proof nor a refutation of
the simultaneous exclusion follows before the final two packets.
[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7662285681).

### Kernel-checked geometric contact criterion

`jet_ne_zero_iff_unique_contact` proves the exact weighted first-jet test
over a domain. If the product of the packet values is zero, and no
directional weight vanishes on the packet, then the jet is nonzero if
and only if there is exactly one zero value. The zero-norm hypothesis
is essential: trace cancellation may give zero jet without any contact.
Applied over the algebraic closure of the residue field, the factor
`1-X` is nonzero on every nonidentity root. The disjoint simple root
identification, requiring primes not dividing the degree, is the written
argument above; it is not formalized by the new lemma.

The clean reconstructed checkout with the new lemma passed
`lake exe cache get`, eight unit tests, and the ordinary
Lean/Mathlib 4.36.0 verifier (5910 build jobs and both kernel replays).
The exact cut remains 24 of 26 packets until the two numerical checks
are completed.

### No omitted binary contact

For any odd \(n>1\), write \(2^e\le n<2^{e+1}\).
In \(L=\operatorname{lcm}(1,\ldots,n)\), \(v_2(L)=e\).
The only index \(i\in[1,n]\) divisible by \(2^e\) is \(i=2^e\).
Thus \(L/i\) is odd exactly at that index, and the constant coefficient
\(L\) is even. The reduction of \(LF_n\) modulo two is precisely
\(X^{2^e}\). Its value is nonzero at every root of \(X^n-1\).
Since \(n\) is odd, \(X^n-1\) is separable in characteristic two,
so this excludes a binary geometric contact (without claiming the
binary angular square test is determined just by contacts).
For \(n=53361\) the sole exponent is \(32768\), checked directly
from the integral coefficients as well.

Lean checks the band uniqueness and nonvanishing monomial lemmas
(`unique_positive_band_multiple`, `monomial_weight_ne_zero`).
The LCM parity reduction and its application are the written argument
above. Eight unit tests and the clean ordinary
Lean 4.36.0 verifier (5910 jobs, both replays, unchanged import counts)
pass.

### Full binary weight reduction in Lean

The later module `Yamamura.Research.DyadicPacketWeight` verifies
`leading_band_lcm_quotient` for every prime, then
`dyadic_normalized_eval` for an arbitrary characteristic-two ring and
`degree_53361_no_dyadic_contact` for the actual candidate. The
expressions use `Nat.lcmUpto` and the integral coefficients of the
cleared harmonic polynomial. This supplies the LCM parity step left
as prose in the preceding note. It does not assert a square class
at 2. Clean ordinary verification: eight unit tests, 6800 build
jobs and all three kernel replays. The new module has 3 direct and
5110 transitive imports; the packet module is unchanged at 4/4665.

### Order-17787 checkpoint

For actual degree 53361, the exact order-17787 value and constant
direction jet are now lowered to conductor 847. The q=7 closing
descent from the conductor-5929 state, reusing its first three
translates, took 10m34.373s with one FLINT thread. The four remaining
raw translates took 364.722s (peak 3,334,284 KiB for that stage).
A direct product of the 14 automorphisms fixing the conductor-847
root agrees with both relative entries independently modulo each of
998244353, 1000000007 and 1000000009.
This is a relative checkpoint, not an absolute norm or a GCD result;
the exact cut still contains 24 of 26 conductors.

### Full leading-band identity

The same module now verifies the complete reduction in every
characteristic-\(p\) field when \(p\) is prime,
\(p^e\le n<p^{e+1}\), and \(e>0\):
\[
 \bigl(LF_n\bigr)(x)
 = (L/p^e)\,
 \left(\sum_{t=1}^{\lfloor n/p^e\rfloor} t^{-1}x^t\right)^{p^e}.
\]
Here \(L\) and \(L/p^e\) are formed in the naturals before casting.
The kernel proof checks that only indices \(p^e t\) survive, that
\(p\) does not divide the reduced indices \(t\), that the quotient
coefficients have the stated common scale, and that Frobenius fixes
their prime-field coefficients. The band quotient lemma also shows
the common scale is nonzero. The \(e>0\) hypothesis is intentional:
if \(p>n\), the actual harmonic polynomial with its constant term
must be used, rather than this identity.
Clean Lean/Mathlib 4.36 ordinary verification again passed 6800
build jobs, all three kernel replays and eight tests, without
changing import counts. This establishes the characteristic-\(p\)
starting weight, not the ramified higher digits, Hasse signs, or an
additional exact absolute packet cut.

### Independently restartable orbit and projection cuts

The public staged checker saves balanced subgroup prefix products
separately, then the value and jet after each retained CRT channel term.
For the closing product it uses the two orbit halves with the second
shifted by the first half's length. In the wild case only channel zero
survives; in the tame case one additionally subtracts the correctly
rotated channel (q-1). Jets use the ordinary two-factor product rule.
The program binds the checkpoint directory to the input SHA-256 and
the descent prime. An interrupted closing step is marked partial and
does not emit an alleged complete relative value.

    python3 Yamamura/Research/check_staged_relative_norm.py /tmp/tensor.py
    python3 Yamamura/Research/check_staged_relative_norm.py /tmp/tensor.py \
      --input /tmp/lower-input.tensor --prime 7 --parts /tmp/staged-parts \
      --output /tmp/lower-output.tensor

Forty deterministic exact controls use wild and tame descents and
interrupt the closing product after one term. At the actual degree
53361 and order 147, the program stopped after three of seven
channel terms, restarted, and the subsequent absolute value and first
jet exactly matched the already certified packet. These controls
test the arithmetic/restart path, not the two still-open absolute
cuts; the resource timings for the large order-17787 checkpoint
above used the original exact projection.

The next exact relative step on order 17787 is also complete: the tame
q=7 closing descent from 847 to 121 took 12m51.381s with one FLINT thread.
The final relative value and first jet both match direct products of the
84 translates fixing the embedded conductor-121 root at each of the
three independent machine primes. The outstanding descent for this
packet is 121→11→1, followed by the exact union GCD against the 24-packet
seal. The order-53361 packet remains a separate unresolved cut.

### Kernel-checked incremental support certificate

`PacketSupportCertificate.certified_contact` combines the prime
divisibility of the one-GCD carrier with the exact weighted first-jet
criterion. Over the residue field of a specified prime, if the new
packet has any contact at all and its union carrier is one, it has
exactly one contact and the old packet union has no contact there.
`certified_union_step` checks that an old at-most-one-contact
property is preserved on adding this new packet. The three
zero-test hypotheses connect the measured integer norm, jet, and
previous product to the corresponding residue-field expressions;
multiplication by a unit, including a sign, is allowed. These
hypotheses must still be justified for the resultant data; the
kernel certificate does not evaluate the large integers.

Clean Lean/Mathlib 4.36 verification: 6802 build jobs, all four
project kernel replays, eight tests. The new certificate module
has two direct and 4666 transitive imports, fixed Target unchanged.

The staged relative checker now uses an already completed prefix
when forming its next prefix, and processes coefficient sections
without retaining both redundant coefficient buffers. Its optional
`--prune-prefixes` flag prunes strictly earlier orbit checkpoints
only after both retained halves exist; the two halves and closing
progress are kept. The 40 exact controls and partial actual order-147
replay pass with pruning; the actual final relative byte stream is
identical with and without it. This is a storage/restart change,
not a new absolute packet cut or a measured large-input speedup.

### Resultant reduction and exact state induction in the kernel

`PacketResultantReduction` proves the three previously separate
algebraic links. Monic resultants reduce across a coefficient ring map
even when the second polynomial loses degree. The affine-family
resultant has first coefficient equal to the weighted omission sum
over the roots, and taking that coefficient commutes with residue
reduction. Finally, when the conductor is nonzero in an algebraically
closed residue field, the reduced cyclotomic factor splits into exactly
its distinct primitive roots; different positive conductors have
disjoint primitive-root sets.

The theorem `certified_cyclotomic_state_step` applies these facts to
the actual integer cyclotomic resultant and constant-direction jet:
it permits stripping a prime-to-the-place factor from the norm and
taking the signed jet's magnitude. If the new carrier is not divisible
by the selected prime, the theorem both preserves the old at-most-one
contact property and maintains the residue zero-test for the
accumulated product. In particular the induction can exclude one
specified prime from its claim (here the known 43), rather than require
every carrier at every earlier step to equal one. The numerical
resultant/jet equations and GCD values remain input certificates
from exact arithmetic, not giant computations inside Lean.

The clean reconstructed checkout passed 6808 build jobs, all five
kernel replays, and eight tests with Lean/Mathlib 4.36.0.
The reduction module's import counts are 5 direct / 4669 transitive.
Neither this proof nor the stage replays change the current 24-packet
absolute cut.

### Independent shallow local checks at the actual degree

At a degree prime \(p\in\{3,7,11\}\), let \(e=\lfloor\log_p(53361)\rfloor\), and
let \(b,c\) be the quotients by \(p^e,p^{e-1}\), respectively.
Modulo \(p^2\), the identity weight \(p^eF_{53361}(1)\) is the sum of
the inverses for the \(b\) top indices plus \(p\) times the sum of
the inverse reduced indices through \(c\) prime to \(p\). The constant
and all lower denominator bands vanish. This gives residues 6 mod 9,
17 mod 49, and 22 mod 121, respectively. The table and every modular
inverse used are checked in the kernel.

Here \(v_p(n)=2\) and \(e\ge3\). At a pure \(p^2\)-root of unity,
evaluation has the same residue modulo \(p^2\) as at 1: indices
divisible by \(p^2\) do not change, and every other normalized
coefficient is divisible by \(p^2\). Thus the pure nonidentity
\(p\)-power roots have identical shallow valuation and angular residue.
There are \(p^2-1\) of them, an even number. The mixed tame fibers
have unit weights: the new module proves the nonidentity exclusion
at 3 and 11, and exclusion even at identity at 7.
The regular unit products at 3 and 11 are 1: their band factors are
\(X(1-X)\) and \(X(1-X)(1-4X)\); the tame orders 5929 and 441 reduce
to 1 modulo 3 and 11, and \(4^{441}=4\) in characteristic 11.

At 7, the remaining quadratic is \(1+4X+5X^2\).
For a root \(t\) its relation is \(t^2=4+2t\), and Lean checks
\(t^{1089}=4t\). The numerator and denominator norms of
\((t^{1089}-1)/(t-1)\) are 6 and 2; multiplying their ratio by
\(5^{1088}=5^2\) gives 5. This independently checks the regular
nonsquare unit at the noncolliding prime 7. The local norm argument
uses the exact stationary resultant of the monic derivative of
\(F_n\); the rational factor \(n\) and valuation renormalizations
have square class one at this odd square degree.
At 43 the module checks both marked leading-band evaluations
and the arithmetic sign inputs (including \(21\cdot36\cdot41=36\)
in the residue field). The full local Hasse profiles and geometric
root census still come from #846; these additional lemmas do not
prove those local-field sign formulas or either open absolute cut.

The new `Anchor231LocalDigits` module has 3 direct / 2858
transitive imports. Clean ordinary Lean/Mathlib 4.36 verification
passed 6810 build jobs, six kernel replays and eight unit tests.

### Resuming a multiplication itself

For inputs too large to keep both full records and their conjugates
in memory, `check_staged_cyclic_product.py` indexes the tensor
record once and reads only the next coefficient blocks. The rotated
right operand is obtained by index permutation in the cyclic ring.
Linearity of cyclotomic reduction makes the sum of individually
projected contiguous-block products exact. For the first jet the
two product-rule channels are accumulated separately from the
constant-value phase; the state stores the precise number of terms
already included. This makes interruptions inside one large
multiplication recoverable. It is not an asymptotic speed claim.

    python3 Yamamura/Research/check_staged_cyclic_product.py /tmp/tensor.py
    python3 Yamamura/Research/check_staged_cyclic_product.py /tmp/tensor.py \
      --left /tmp/orbit-left.tensor --right /tmp/orbit-right.tensor \
      --exponent 64 --width 8 --parts /tmp/product-parts \
      --output /tmp/product.tensor

A JSON output path instead of a tensor path keeps the value and jet
components in their existing files without allocating a second
combined copy. Subsequent calls can read that component manifest
after checking both SHA-256 values. The manifest and components
belong to the same workspace directory tree. The block width and
input hashes bind each partial state; a deliberately interrupted
run emits no purported complete output. Twelve exact block controls
and a no-copy chained calculation passed. At the actual degree
53361, an interrupted and restarted rotated product for order 147
exactly agrees with the eager product; no giant-packet speed or
memory measurement is inferred.

For the unfinished order 17787, the first five raw conjugates in the
order-121 quotient are now computed and independently checked at
three machine primes. The final multiplication to make the left
prefix took 598.968s (peak 4,298,880 KiB for the whole prefix).
This is an exact saved partial orbit, not yet a relative result at
11 or an absolute cut.

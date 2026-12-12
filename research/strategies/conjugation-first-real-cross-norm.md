# Conjugation-first exact norms on the remaining mixed tower

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651198575).
Refs #24 (exact real trace norm), #755 (conductor norm descent),
#776 and #777 (conductor-33 high modulus and cross support).
The aim here is a resource-bounded, exact norm interface for
the three remaining packets \(5929,17787,53361\) at \(231^2\).
The general discriminant parity problem is not asserted solved.

Let \(A=L_nF_n\) and \(Q\) be the 1,539,456-bit high
conductor-33 norm from #776. A modular computation of
\(W_d=\operatorname{Res}(\Phi_d,A)\) suffices: \(\gcd(W_d,Q)=1\)
excludes **every** overlap prime, not just a finite range.
At the starting point the 22 other packets are already excluded
and #777 isolates a prime above \(10^{10}\) but does not determine
its depth parity. The present reduction applies to all residues
modulo the true \(Q\), without assuming \(Q\) prime.

## 1. Close complex conjugation first

In \(K_d=\mathbb Q(\zeta_d)\), first replace \(A(\zeta_d)\) by
\[
  B=A(\zeta_d)A(\zeta_d^{-1}),\qquad
  N_{K_d/\mathbb Q}(A(\zeta_d))=N_{K_d^+/\mathbb Q}(B).
\]
Compute \(B\) by a circular autocorrelation, keeping only the
nonnegative differences; each omitted negative difference is
represented by the matching reciprocal term. Store symmetric
vectors as \(c_0+\sum_{i>0}c_i(X^i+X^{-i})\), \(i\le(d-1)/2\),
modulo the root period and the cyclotomic polynomial. A product
needs the ordinary and reversed convolutions:
\[
  (X^i+X^{-i})(X^j+X^{-j})
     =(X^{i+j}+X^{-i-j})+(X^{i-j}+X^{j-i}).
\]
Wrap the indices by \(X^d=1\), counting the zero difference
twice. This stores only one reciprocal half between products
and allows the two convolutions to be built sequentially.

Reduce by modulus stride using
\(\Phi_d(X)=\Phi_{\mathrm{rad}(d)}(X^{d/\mathrm{rad}(d)})\).
The representative obtained from normal-basis reduction
need not be literally symmetric in its coefficients. Repack
it by adding its conjugate, **not** by dividing by 2
prematurely modulo \(Q\). This doubles the actual field
element, since that element is real. Every product and
normalization tracks its scalar exponent of 2, which is
removed exactly at the terminal scalar. This avoids
artificially converting small odd coefficients to large
half-\(Q\) residues. The tagged computation is valid over
a composite modulus, as 2 is a unit there.

## 2. Keep the odd relative contractions in the half ring

For a repeated prime \(p^2\mid d\), use the order-\(p\)
automorphism \(X\mapsto X^{1+d/p}\). It fixes \(X^p\)
and acts on the stored symmetric modes by a permutation.
The cyclotomic extension and the real extension both have
degree \(p\); the same orbit product is the real relative
norm. After multiplication, its normal-basis representative
has only exponents divisible by \(p\), since it lies in the
image of \(X^p\) and \(\Phi_d=\Phi_{d/p}(X^p)\).
Contract these coordinates to \(d/p\) and keep the tags.
At squarefree \(d\) enumerate the units modulo inversion
and take the remaining norm by subgroup cosets.

For 17787 and 53361, first use #777's ternary tensor contraction
on \(3D\) or \(9D\) down to \(D=5929\), then switch to the new
real representation. A separate export of the intermediate
ternary weight avoids having to take its absolute norm in the
full degree-4620 ring. An optional block-size rule uses the
actual input coefficient widths. The conservative option
keeps only temporary convolution slices instead of persistent
copies.

## 3. Replays

Exact comparisons against the separate full cyclotomic norm:
52 direct symmetric-norm checks and 20 combined ternary/real
checks, including composite moduli with prime powers. Both
the ordinary route and the conservative/adaptive route were
exercised. Python uses 3.12.16, python-flint 0.9.0, SymPy 1.14.0.
Lean checks the Laurent product, conjugate invariance and
scalar-tag arithmetic, not the full number-field reduction
or the large arithmetic.

- **python3 Yamamura/Research/check_real_half_packet_norm.py --controls**
- **python3 Yamamura/Research/check_real_half_packet_norm.py --controls --conserve --adaptive**
- **python3 Yamamura/Research/check_real_half_packet_norm.py 5929**
- **python3 Yamamura/Research/check_real_half_packet_norm.py 17787**
- **python3 Yamamura/Research/check_real_half_packet_norm.py --conserve --adaptive 53361**

Only an exact returned unit gcd resolves a packet. A successful
conjugation or wild contraction by itself does not.

An optional squared-tail mode stops the real recursion below
degree cut-off 900. If \(C\) is the then-current real element,
\(N_{K/\mathbb Q}(C)=N_{K^+/\mathbb Q}(C)^2\). Thus an ordinary
tail norm, ignoring the unit tag of 2, has the same rational
prime support. This mode certifies support only, not the
unscaled residue value. Its support equivalence is checked in
the small controls.

On the actual conductor 847, the conservative/adaptive real
route reproduced the known unit gcd in 97.72 s with
1,449,020 KiB peak RSS under concurrent load. This is an
end-to-end arithmetic control, not a faster-runtime claim.
The target unit gcds for 5929, 17787, and 53361 must be
reported separately after they complete.

## Word-sized CRT for the initial wild contraction

A separate checkpoint interface avoids multiplying large
integer polynomials in the first \(q=7\) contraction.
Fold \(A=L_nF_n\) modulo the root period \(d\); write
\(B=\mathrm{Norm}_{K_d/K_{d/q}}(A)\) in its integral power basis.
For each auxiliary word-sized prime \(\ell>n\), form the
folded harmonic coefficients by the ordinary inverse recurrence
in \(\mathbb F_\ell\), descend the exact relative norm, and
keep only the coefficients at exponents divisible by \(q\).
A binary CRT tree reconstructs the individual signed
coefficients of \(B\).

Here is the exact height budget. If \(2^h>L_n(n+1)\),
every coefficient of the folded input has magnitude
less than \(2^h\). The unprojected circular \(q\)-fold
product has coefficient magnitude at most
\(d^{q-1}2^{qh}\). Reduction by the stride representation
of \(\Phi_d\) handles at most \(\mathrm{rad}(d)\) monomials
for each stride. Let \(C\) bound the largest coefficient
of \(X^i\bmod\Phi_{\mathrm{rad}(d)}\) for
\(0\le i<\mathrm{rad}(d)\). The same bound times
\(\mathrm{rad}(d)\,C\) holds after projection. Auxiliary
product greater than twice this bound certifies exact
signed reconstruction, not only residue agreement.
Unused small prime checks corroborate each reconstructed
coordinate.

An independent small full norm control at \(n=441,d=147\)
passed. A conservative \(d=5929\) first-stage height budget is
539018 bits. The refined circular \(\ell^1\) bound is 538940 bits. A representative 96-word-prime sample produced
660 residue coordinates per prime and a 5761-bit CRT
modulus in 3.57 seconds under concurrent load; this is a
benchmark, not a complete norm certificate. The actual
mode requires the full CRT product and a completed tail
norm at conductor 847 before recording a gcd.

Replay:
**python3 Yamamura/Research/check_wild_cross_crt_stage.py**
for the small exact control, **--bench 96** for the
representative stage, and **--actual** for the full cut.

The complete first contraction at the actual 5929 input was
reconstructed from 8,984 word primes in 246.06 s, including
three unused-prime coefficient checks. Its resulting normal
polynomial at conductor 847 has degree 659 and height
538815 bits. This is the exact first stage, not by itself a
unit gcd against the conductor-33 modulus.

For a ternary companion, first take the conjugate product in the
circular tensor ring with periods \(d\) and \(m=3^k\), before
imposing either cyclotomic relation. Every automorphism permutes
the modes. The coefficient one-norm is submultiplicative and
bounded by \((L_n(n+1))^{7\varphi(m)}\) for the two relative norms
together. In the primitive 3-part basis, the constant coordinate
is the circular row indexed 0 minus the one indexed \(2m/3\),
because \(\Phi_m(Y)=1+Y^{m/3}+Y^{2m/3}\). These were disjoint
rows; taking their difference does not increase the one-norm.
All other coordinates are zero after projection to the primitive
\(d\)-part, by relative norm invariance. This proves the height
budgets 1077870 and 3233590 bits after applying the stride
remainder estimate above. Both generalized
CRT interfaces agree with complete exact norm controls at
147 and 441. Do not count a partly sampled CRT stack.

### Completed conductor-5929 cut

The actual run completed the modular norm at conductor 847 after
the signed CRT reconstruction. The exact output is **CRT cross
5929 gcd bits 1**: the gcd is one, and no prime dividing the
conductor-33 high modulus occurs in the conductor-5929 packet.
There are now unit cross certificates for 23 of the 25 other
packets. Only 17787 and 53361 still need full cross cuts.
No lifetime or parity claim is made about the unresolved
intersection. This run needed no factorization of \(Q\) and did
not expand the absolute integer norm \(W_{5929}\).

For a long two-stage replay, **--stage-output /tmp/stage.hex**
saves the verified first-stage polynomial locally before the
tail. Continue that same saved computation with **--resume
/tmp/stage.hex --stage-sha256 HASH**, using the hash printed
by the original run. The reader checks configuration, hash,
coefficient height, and three unused primes. This is local
checkpoint integrity, not a substitute for a full CRT replay
from untrusted data. No large intermediate is committed.

## Independent split-field transform backend

For the same first-stage polynomial, one can instead choose primes
\(\ell\equiv1\pmod{D}\), \(D=3^k d\), with \(d=5929\), and evaluate at
the primitive \(D\)-th roots directly. This changes the **auxiliary**
prime set, not the support primes being tested. Let \(m=3^k\),
\(e=d/7\), and take \(\zeta\) of order \(D\). The reference coordinates
use \(X=\zeta^m\), \(\omega=\zeta^d\), and \(Y=X^7\). For a primitive
base index \(h\bmod e\), precisely the primitive indices
\(i\equiv h\pmod e\) lift it. Thus the relative norm at \(Y^h\) is
the product of the folded harmonic evaluations at
\(\zeta^{(m+d)i}\) over those indices, with the scalar contribution
\(L_n^{7\varphi(m)}\). Here \(m+d\) is a unit modulo \(D\),
so all lifts appear once and in the same coordinates as in the
reference ternary tensor contraction.

Assign zero values to nonprimitive \(e\)-th roots and perform the
inverse discrete Fourier transform over \(\mathbb F_\ell\).
The interpolant of degree below \(e\) agrees with the relative norm
at every primitive root; the two therefore have the same reduction
modulo \(\Phi_e\). Values at omitted roots impose no extra constraints
on the remainder. Every prime is greater than \(n\), so the harmonic
denominators, transform length, and roots-of-unity orbit are valid.
The C forward transform evaluates only primitive indices; at every
recursive divisor of \(D\), the image of a primitive index is still
primitive. A radix is at most 11 and a residue is below \(2^{61}\),
so the unsigned 128-bit dot accumulations fit with room to spare.
The older Python-FLINT tensor backend remains the default and checks
three extra primes after the exact-height CRT reconstruction.

Replay from the repository root (GCC 14.2.0 on x86-64 was used):

```sh
cc -O3 -Wall -Wextra -Werror -fPIC -shared \
  Yamamura/Research/wild_cross_split_dft.c -o /tmp/yam-split-dft.so
export YAM_SPLIT_DFT=/tmp/yam-split-dft.so
python3 Yamamura/Research/check_wild_cross_crt_stage.py --split-controls
python3 Yamamura/Research/check_wild_cross_crt_stage.py --bench 200 --ternary 2 --workers 1
python3 Yamamura/Research/check_wild_cross_crt_stage.py --actual --ternary 2 --workers 8
```

The 48 coordinate-wise comparisons include every ternary layer
at the actual degree 53361, and independently smaller degrees.
The benchmark does not certify the final gcd.

For conductor 53361, a 200-prime split sample (one worker)
reconstructed 660 coefficient residues modulo a 12,001-bit
product in 3.88 s under concurrent load. The 48 checks also passed
with the C undefined-behavior sanitizer enabled. Under the split
backend, all three full small CRT-and-tail controls agree with the
independent direct norm. In Lean 4.36, `SplitFourierCoefficient.scaled_inverse`
checks the inverse character sum without assuming division, while
`PrivateOddNormPrime.exists_large_private_odd` converts a coprime
nonsquare factor and a small-prime exclusion into a private odd
valuation. Neither lemma claims to verify the C implementation, the
large integer computations, or the final discriminant theorem.

### Completed conductor-17787 cut

The original word-prime tensor backend completed the exact
17787 to 847 contraction with 17,965 auxiliary primes. The
signed reconstruction has degree 659 and coefficient height
1,077,629 bits, below the 1,077,870-bit bound. It took 446.83 s
through the independent three-prime checks. The locally saved
stage SHA-256 was
`f15e6eda8c6aea8f22ff4db9e98965f15dabab80cc6b113909c2d119a64b85dd`.
The conductor-847 modular tail completed successfully:
**CRT cross 17787 gcd bits 1**, in 10 min 55.944 s total.
Thus \(\gcd(Q,W_{17787})=1\) exactly. Of the 25 other packets,
24 are now fully excluded. The only remaining full gcd is
at conductor 53361; no new parity conclusion is drawn yet.

Replay using the original backend, without `YAM_SPLIT_DFT`:
`python3 Yamamura/Research/check_wild_cross_crt_stage.py --actual --ternary 1 --workers 8`.

### Fallback when a cross gcd is nonunit

A unit cross gcd is a sufficient result, not a necessary one.
Let \(R\) be the product of the competitor norms, or any
representative of that product modulo \(Q\). Start with
\(S=\gcd(Q,R)\) and replace \(S\) by \(\gcd(Q,S^2)\) until
stable. The initial gcd specifies the support to be removed;
each step doubles its prime exponents up to the exponents
in \(Q\), so it terminates. The quotient \(C=Q/S\) is
coprime to \(S R\): the stable gcd equation gives
\(S\gcd(C,S)=S\), and any divisor common to \(C\) and \(R\)
also divides the initial gcd and hence \(S\). Thus a nonsquare
\(C\) is enough for an odd private valuation even if \(S>1\).
The certificate uses gcds and a square test, not factoring.

Lean 4.36 checks the stable certificate
`PrivateOddNormPrime.coprime_of_support_saturation`.
The Python control `--peel-controls` exercises six integer
cases, including nonunit overlap with nonsquare remainder
and total removal. The actual command prints the additional
private-cofactor check only on nonunit return; it is relative
to that one packet unless the rest have already been excluded.

### Completed conductor-53361 cut

The split-field replay used all 53,894 auxiliary primes. The
signed 847-stage reconstruction has degree 659 and maximum
coefficient height 3,232,886 bits, below the 3,233,590-bit
height bound. The reconstruction, including the independent
three-prime reference checks, took 547.26 s. Its local
checkpoint had SHA-256
`90b74b3623e517c7ad609b76c30b3c5b63eda25b9c30035bda370c6e98572920`.
The modular tail completed with exit 0 and
**CRT cross 53361 gcd bits 1**; total wall time was
13 min 21.749 s. Thus the last full cross gcd is one.
Replay the split `--actual --ternary 2 --workers 8` command above.

### Odd private discriminant valuation at \(231^2\)

Combining the 21 unit cuts from #776, the 7623 cut in this
PR, and the three CRT tower cuts, every other packet is
coprime to \(Q=W_{33}/20857\). This includes all 25 other
nontrivial orders \(d\mid53361\), not only the candidate
primes in a finite range. The separate chart also excludes
every prime \(p\le 10^9\) from \(Q\) and certifies one
geometric contact at every prime divisor of \(Q\).

The exact residue \(Q\equiv 5\pmod8\) gives an odd-valuation
prime \(p\mid Q\) with \((2/p)=-1\) by multiplicativity of
the supplementary quadratic character. Since \(p\equiv
1\pmod{33}\) in the chart, one can require
\(p\equiv67\) or \(133\pmod{264}\).
At \(p\) all the other packets and the factors \(20857\),
\(n\), and \(L_n\) are units. The monic derivative
\(F_n'=(X^n-1)/(X-1)\) gives the discriminant, up to the
usual sign, as \(n\prod_{d\mid n,\ d>1}W_d/L_n^{n-1}\).
Thus the valuation of the full rational discriminant at
this \(p>10^9\) is odd, with no cross-order cancellation.
This existence proof does not identify \(p\) and does not
claim that an odd witness is above \(10^{10}\). There were
already separate witnesses for this degree; the new result
isolates the entire high conductor-33 support. It does not
supply a pointwise selector for an arbitrary Q3 odd square.

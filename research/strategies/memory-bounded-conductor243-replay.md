# Memory-bounded conductor 243 replay at 5103²

Refs #1 (scope 7580331363), #525, #537, #550, #553 and #555.
Here \(n=26\,040\,609=5103^2\) and \(U\) is the pinned upper \(R_3\)
cofactor. All exact arithmetic below is reproducible C++/GMP, not
a Lean proof of any of the enormous integral inputs or outputs.

## Exact prime windows

A further 85,159,699 eligible primes \(12\,000\,000\,000<p\le
20\,000\,000\,000\) were tested across 16 disjoint windows for
\(p\equiv1\bmod 3\) and \(p\bmod7\in\{3,5,6\}\).
The 12–16 billion and 16–20 billion counts were 42,807,236 and
42,352,463 respectively. Every pool gcd was 1. Together with #537
and #555 and the negative 7-symbol of \(U\), an odd-valuation
7-nonresidue factor of **\(R_3\)** must therefore occur above
**twenty billion**. This is not an identified prime or a lower
bound for a confirmed surviving factor of the discriminant.

## Exact relative rows at \(a=5\)

The earlier \(j=12\) row was already covered by #553. For every
listed row the native program computed the whole exact
shortened norm and compared it with two original-sum modular
primitive-root products. Each gcd with \(U\) was 1.

| \(j\) | \(t\) | \(n/t\) | norm bits |
|---:|---:|---:|---:|
| 11 | 729 | 35721 | 8343172 |
| 10 | 243 | 107163 | 25057912 |
| 9 | 81 | 321489 | 75159786 |
| 8 | 27 | 964467 | 225409035 |
| 7 | 9 | 2893401 | 676273354 |
| 6 | 3 | 8680203 | 2028726695 |

The bounded exact replay completed the largest row in 22m03s with gcd 1.



## Complete conductor and memory limits

The exact 243-fold checkpoint was reconstructed from the original
harmonic sums and has 1,141,126,806 bytes. Its 243 integer entries
agree modulo each of 26047171, 26049601 and 26053003 with the
original-degree harmonic inverses and LCM computation. Projection
to the earlier 81-fold checkpoint agrees in all 81 exact entries.
The separate staged-fold audit compares both branches against
primitive-root products at all three control primes.

The unblocked complete-conductor run and one concurrent blocked run
terminated with exit 137 before finishing. The revised leaf kernel
packs nonnegative coefficients into limb-aligned blocks. In a
subproduct each positional digit sums at most the block width
many terms, and the chosen lane width bounds it strictly.
For each block diagonal \(s=i+j\), at most two blocks of output
coefficients overlap. After summing the subproducts with \(i+j=s\),
the lower block of coefficients is final and can be scattered
directly into the degree-\(d\) quotient by \(X^d-z\), before
starting the next diagonal. This avoids materializing a wide
array of unreduced convolution coefficients of size \(2d-1\).
Squaring enumerates the upper triangle and duplicates only
off-diagonal subproducts. Per-block width can be bounded
explicitly. The same native descent as #555 applies in the
successive cubic quotients.

The modulo-\(U\) split at 81 has now independently given two unit
branch gcds, agreeing with the unsplit #555 computation. At 243,
the exact 243-fold input and the six modular branch controls are
verified. The bounded second branch is executing the first
cubic descent stage; **neither complete 243 branch is claimed**.
There is no inference of a 729-sector cap from partial rows.

`PackedNormLanes.lean` proves the general no-carry coefficient
extraction theorem: if a block has at most \(L\) slots and the
two factors have coefficient bounds \(A,B\), the convolution
coefficients are at most \(LAB\). Base \(b>LAB\) allows each
coefficient to be extracted from the product of the packed
integers by division and remainder. The module does not verify
GMP limb allocation, memory peaks, the block dispatcher or the
actual numeric inputs. 320 small composite-ring controls and
144 packed/dense comparisons exercised four block sizes.
The relative signed-blocked routine was also checked against
18 dense exact products and squares.

## Reproduction

SHA-256:

- Upper raw \(U\): `e807662be4d29369206517025e56f4ee098871c9d734cac8d26bfbde6aae0ab3`.
- Earlier exact 81-fold checkpoint: `cb4bf96c6fe6f8167b7d8712fd3a62112d24689149d84c88b5eef077c80c73af`.
- Exact new 243-fold checkpoint: `bc2f0c42428f149720265ba0fcafda7baf74940fe9f88a30b290de66b44298f0`.

```sh
for name in prepare_conductor243 check_conductor243_blocked check_r3_relative_blocked; do
  g++ -O3 -std=c++17 -pthread "Yamamura/Research/$name.cpp" -lgmpxx -lgmp -o "/tmp/$name"
done
/tmp/prepare_conductor243 "$FOLD81" "$FOLD243"
/tmp/check_conductor243_blocked --control
/tmp/check_conductor243_blocked --check-fold "$FOLD243"
/tmp/check_r3_relative_blocked --control-packed
for j in 11 10 9 8 7 6; do
  /tmp/check_r3_relative_blocked "$U" 5 "$j" 26040609
done
# Run these separately on a limited-memory host.
/tmp/check_conductor243_blocked "$U" "$FOLD243" 1 9
/tmp/check_conductor243_blocked "$U" "$FOLD243" 2 9
```

For the two additional prime windows, use the #537 source
`Yamamura/Research/check_inert7_small_conductor.cpp` in commit
`e10f04ad34e79ba94fbd35d579970fa56007e3e7` and replace only
`hi<=4000000000ULL` with `hi<=24000000000ULL`. Its
`--pool-r3 "$U" lo hi` mode used inclusive half-billion windows
with `hi=12500000000,13000000000,...,20000000000`. The trimmed preparation script reconstructed every byte of the
original 243-fold input; its 58-second replay rechecked all
coefficient controls. The small signed row j=11 was also rerun
with the bounded version and reproduced the exact gcd and bit
length. The native replay used GCC 14.2.0 and GMP 6.3.0. The verification build uses
Lean/Mathlib 4.36.0, Python harness tests and ordinary
`scripts/verify.py`; the final conjecture is open.

All shortened rows for a=5 are now covered. The next unresolved tests are
both actual complete 243 branch gcds (see the later replay status below). If they are all units, combine
with #553/#555 to restrict the remaining sector to p≡1 mod729.
If not, report the resulting common factor rather than claiming
an exclusion. All-degree selection remains separate.

## Follow-up: fixed reciprocal and signed lane verification

The optional `--fast` path precomputes
\(\mu=\lfloor AD/U\rfloor\) with \(A=2^{b-1}\), \(AD=2^{2b+9}\)
and \(b=\operatorname{bits}(U)\). For \(0\le x<AD\), compute
\(q=\lfloor\lfloor x/A\rfloor\mu/D\rfloor\). The theorem
`FixedReciprocalBound.bound` proves \(qU\le x<qU+3U\),
so at most two subtractions normalize \(x-qU\).
Out-of-range and negative arguments still use ordinary GMP reduction.
`PackedNormLanes.signedDecode_pack` also verifies sequential
balanced digit extraction for the signed shortened-norm path.

```sh
/tmp/check_conductor243_blocked --check-reciprocal "$U"
# Optional, after the comparison command has passed:
/tmp/check_conductor243_blocked "$U" "$FOLD243" 1 9 --fast
```

On the pinned modulus, 18 exact comparisons matched GMP, including
six boundary cases and 12 generated operands. For the latter 12
samples in the timed replay, GMP reduction took 17.15 s versus
14.45 s for the fixed reciprocal (1.48 s one-time setup). A
separate initial timing was 17.67 s versus 12.62 s (1.21 s setup).
These are measurements of scalar remainders only with concurrent
work; no end-to-end speedup or completed large branch is implied.

## Follow-up: restart the complete norm at any cubic-term boundary

The restartable replay first adds the mixed term
\(-3zabc\), then adds \(a^3\), \(zb^3\), and \(z^2c^3\) in that
order. Once a cube has accumulated, its source vector is no
longer read and is released. `CubicCheckpointOrder.lean` verifies
this order, equality after any pause, and the two nontrivial
release rules in an arbitrary commutative ring. This verifies
the algebraic schedule, not the native file format.

The replay writes the accumulator, live coefficient vectors and
term counter into an atomically replaced, synced checkpoint.
The header binds it to the SHA-256 hashes of both raw input files
and the branch number. A payload digest catches accidental
corruption, a lock rejects competing writers, and loading checks
the stage, vector sizes, and residue ranges. This is a restart
mechanism, not a proof that an externally manufactured checkpoint
was computed correctly.

```sh
g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_conductor243_checkpoint.cpp \
  -lgmpxx -lgmp -lcrypto -o /tmp/checkpoint-243
/tmp/checkpoint-243 --check-journal
ulimit -c 0
python3 Yamamura/Research/check_conductor243_checkpoint_cli.py /tmp/checkpoint-243
# Save after one new term; rerun the same command to advance again.
/tmp/checkpoint-243 "$U" "$FOLD243" 2 7 --fast --journal "$JOURNAL2" --steps 1
# Drop --steps to finish with a branch gcd. Do not run both large branches together.
/tmp/checkpoint-243 "$U" "$FOLD243" 2 7 --fast --journal "$JOURNAL2"
```

Thirty independent finite-field root products matched after 270
reopens at term boundaries; wrong input, corrupt and truncated
files, and competing writers were rejected. The production CLI
also matched one-shot results and direct roots for both branches
in a toy CRT cofactor, across 32 fresh one-term invocations with
changing lane widths and alternating reduction backends.
Both branch journals were byte-identical to their one-shot
versions (branch gcds 487 and 1), and two changed-fold and two
wrong-branch attempts were refused. Lean 4.36.0, the eight project tests and the
ordinary verifier (4,200 jobs and kernel replays) passed.
The large actual branch gcds are still separate computations.

## Independent unsplit replay option

In \(S[X]/(X^{2h}+X^h+1)\), a product lane at exponent \(k\)
can first be moved to \(r=k\bmod 3h\). If \(r<2h\), add its
coefficient to slot \(r\); otherwise subtract it from slots
\(r-h\) and \(r-2h\). Thus wraparound in the unsplit quotient uses
only additions/subtractions, not multiplication by a dense root
\(z\). The new runner uses centered modular representatives,
bounded limb-aligned signed blocks, and direct lane extraction.
Lean formalizes the period, the two-slot rule, and the balanced
carry at a limb boundary in `UnsplitCyclotomicDeposit.lean`.

```sh
g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_conductor243_unsplit.cpp \
  -lgmpxx -lgmp -o /tmp/unsplit-243
/tmp/unsplit-243 --control
/tmp/unsplit-243 --check-fold "$FOLD243"
# A full independent alternative; do not overlap it with either large branch.
/tmp/unsplit-243 "$U" "$FOLD243" 7 --fast
```

The limb-aligned version passed 300 independent primitive-root
norm comparisons at conductors 3 to 243, and nine on the exact
pinned 243-fold reduced modulo the three comparison primes.
This is an alternative implementation, not a measured
end-to-end improvement on the pinned giant modulus. No fully
unsplit 243 gcd is claimed from these checks.

## Follow-up: exact scan through 24 billion

A further **41,998,703** primes passed the same census filter
in 16 consecutive quarter-billion windows covering
\((20\,000\,000\,000,24\,000\,000\,000]\). Every product gcd
with the identical raw \(U\) was 1. The odd 7-nonresidue prime
of the upper \(R_3\) cofactor therefore exceeds **24 billion**;
it is still not identified, and this is not an odd valuation
of the full discriminant until cancellation is ruled out.
The complete conductor-243 branch jobs are separate.

Use the same 24-billion-bound build of the #537 pool backend as
above, with these smaller intervals:

```sh
for hi in $(seq 20250000000 250000000 24000000000); do
  lo=$((hi-249999999))
  /tmp/inert7 --pool-r3 "$U" "$lo" "$hi"
done
```

Prime counts in order:
`2635727,2633037,2631398,2630216,2629451,2626950,2627191,2625060,`
`2624700,2621992,2622860,2619812,2618245,2618546,2616791,2616727`.

The faster unsplit leaf uses three length-\(h\) block products
rather than four. For \(y=X^h\) satisfying \(y^2+y+1=0\),
\[
(a+yb)(c+yd)
  = (ac-bd)+y\bigl((a+b)(c+d)-ac-2bd\bigr).
\]
The three-product identity is also verified in
`UnsplitCyclotomicDeposit.lean`. The faster leaf repeated the
300 primitive-root checks, nine exact-fold modular checks,
and 200 exact comparisons of products/squares against the
earlier direct leaf. On the included synthetic 4,000,000-bit
modulus, width 54, cap 7, the product took 38.06 s (direct)
versus 27.04 s (three products); the square took 22.99 s
versus 17.27 s. Both outputs were identical. The single
benchmark was run with other work active; it is not a timing
of the full pinned 243 norm.

Example: `/tmp/unsplit-243 --bench-blocks 4000000`.

## Conditional residue-sector closure

`RelativeSectorClosure.next_power_of_collision` verifies the
index argument independently of the numeric backend. Given a
period divisible by \(b\), take the greatest depth \(a\le A\)
for which \(b^a\) divides the period. If \(b^{A+1}\) does not
divide it, this \(a\) is exact. A row \(j\le a\) is excluded
by the full caps, and a row \(j>a\) by the relative caps at
that exact depth. Specializing \((b,A,J)=(3,5,12)\) and the
period to \(p-1\) gives `candidate_mod729`. It is a
conditional implication, not a proof of the two missing full
243 branch gcds.

## Lean verification status

`Yamamura.Research.CubicCheckpointOrder`, `FixedReciprocalBound`, `PackedNormLanes`, `RelativeSectorClosure` and `UnsplitCyclotomicDeposit` compile under Lean 4.36 and are kernel-checked: balanced packing/carry and lane extraction of polynomial products, the reciprocal correction bound, cubic checkpoint resume algebra, the conditional 729-sector inference, and cyclotomic scatter multiplication. Registered as graph nodes `cubic-checkpoint-order-input`, `fixed-reciprocal-bound-input`, `packed-norm-lanes-input`, `relative-sector-closure-input` and `unsplit-cyclotomic-deposit-input`. The giant native gcds and the complete conductor-243 gcd remain unformalized.

## Actual branch-1 completion

On the pinned upper cofactor and the pinned 243-fold, the diagonal blocked
lane-9 replay returned **branch 1 gcd exactly 1**. All four cubic levels
finished in 45m17.137s wall time, with 4,482,040 KiB peak RSS. This is an
actual exact pinned-input result, not a guard-prime test.

The branch-2 replay is still needed, and started only after branch 1
terminated. It uses a term-boundary checkpoint; #562 provides the
independent folded inverse criterion and a compatible, size-gated
arithmetic backend for later stages. No 729-sector upgrade is asserted
before the second UNIT result.

# Exact real trace tower for the full norm at powers of three

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7582141709)), #555, #559 and #561. This studies full norm evaluation, not the real cross-index cuts of #561. Neither the fixed target nor the active route is changed.

## Algebraic conversion

For \(m=3^k\), let \(G_0(T)=T+1\) and
\(G_{j+1}(T)=G_j(T^3-3T)\). The real polynomial \(G_k\) is
monic of degree \(m\). For any unit pair \(x x^{-1}=1\),
\[
 x^mG_k(x+x^{-1})=x^{2m}+x^m+1.
\]
Lean constructs the algebra equivalence from the monic
cyclotomic quotient to the quadratic quotient
\(x^2-Tx+1=0\) over the real trace ring \(R[T]/G_k\),
over an arbitrary commutative coefficient ring. The maps
send the trace generator to \(x+x^{-1}\), and the two
maps are verified to be inverse on the generators.

For a folded harmonic coefficient list, Horner evaluation
in the quadratic basis gives \(A(T)+B(T)x\), advancing
\((A,B)\) to \((c-B,A+TB)\) when prepending the coefficient
\(c\). Its relative quadratic norm is
\[
 H(T)=A^2+TAB+B^2.
\]
`real_horner_norm` checks the equality of the full
cyclotomic evaluation norm and the norm of this quadratic
product in the half-degree trace algebra. This is a theorem
for arbitrary supplied coefficient lists, not a check of
the billion-bit numeric input on the pinned modulus.

## Cubic descent

The relation \(t^3-3t=T\) gives each trace tower step.
Writing the current element as \(a+b t+c t^2\), its relative
norm over the lower trace ring is
\[
 a((a+3c)^2-3b^2)
   +T b(b^2-3c(a+c))+T^2c^3 .
\]
The Lean proof uses the monic quotient power basis, computes
the three multiplication columns, and applies norm
transitivity via the composition equivalence. The formula
reduces the width of the full norm factor from \(2m\) to
\(m\); it is not on that account a measured speedup.

## Reproduce

```sh
python3 -m pip install --target /tmp/yamamura-flint python-flint==0.9.0
export PYTHONPATH="/tmp/yamamura-flint${PYTHONPATH:+:$PYTHONPATH}"
python3 Yamamura/Research/check_real_cubic_trace_tower.py --fold "$FOLD243"
python3 Yamamura/Research/check_real_cubic_trace_tower.py --benchmark-bits 300000
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The code checked 120 finite-field primitive-root products
against both real and complex descent over composite
coefficient rings. On the exact pinned fold the real and
direct complex products agreed at the three guard primes
26,047,171, 26,049,601 and 26,053,003.

In one synthetic 300,000-bit conductor-81 test, the
exactly matching real and complex calculations took 4.077 s
and 1.799 s respectively. In the real version, about 2.903 s
went to building the quadratic trace product and 1.174 s to
the cubic descent. The real path is therefore an independent
verification option, not a recommendation to replace the
running pinned-modulus branch-2 replay. It has not computed
that branch or the full pinned \(R_{243}\) gcd.

Lean 4.36 / Mathlib 4.36 ordinary verifier passed (4,202 jobs, kernel replay and audit) in a clean main-based worktree; all eight Python harness tests passed. Remote source was compared byte-for-byte to the executed file.

## Balanced quadratic fold control

A divide-and-conquer version folds contiguous coefficient lists
using the verified `hornerEval_append` rule. Pair multiplication
in the quadratic algebra also has a three-product expression,
checked by `quadratic_mul`. Both sequential and balanced folds
were exercised in all 120 field checks and the three pinned-fold
guard-prime reductions.

In the balanced-versus-Horner sample at conductor 81 and modulus
size 300,000 bits, Horner-real, balanced-real and complex took
3.321 s, 7.220 s and 1.970 s respectively, with identical results.
The real cubic descent itself took 1.426 s and 1.739 s in the two
real trials; the input conversion and quadratic product dominated.
The balanced fold is an independent control, not the recommended
path or evidence of an acceleration at the giant inputs.

The ordinary verifier rerun (4,202 jobs, kernel and axiom audit)
and eight tests passed with the two additional Lean lemmas.

## Lean verification status

`Yamamura.Research.RealCubicTraceTower` compiles under Lean 4.36 and is kernel-checked: the cyclotomic/real-quadratic algebra equivalence over an arbitrary commutative base ring, Horner folding, norm transfer to the half-degree real trace ring, and the sparse depressed-cubic norm step. Registered as graph node `real-cubic-trace-tower-input`. Large-input speedup and the pinned conductor-243 gcd remain unformalized.

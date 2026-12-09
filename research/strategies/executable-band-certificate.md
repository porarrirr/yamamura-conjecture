# Kernel-executable arbitrary-band witness verification

This work formally connects the root-scale and small-band experiments
with the fixed Yamamura polynomial. It uses the exact arbitrary-band
compression from #202 and its #106/#124 discriminant bridge; it does
not propose a universal selection theorem or a new proof route.

## Executable mathematical model

The evaluator stores coefficient lists in descending order. Its ring
representation is proved to preserve addition, multiplication, padding
and trimming. A fuel-bounded long division returns the normalized
mod-by-monic remainder; its proof checks both congruence and the strict
degree bound. Every Euclidean step of the resultant checker is linked
to the Sylvester resultant by

    Res(f,g;m,n) = (−1)^(mn) lc(g)^(m−deg(r)) Res(g,r;n,deg(r))

when f=gQ+r and m,n are the displayed dimensions. Zero and constant
polynomials are handled explicitly, including the empty Sylvester
determinant. This uses no nonzero-resultant assumption. The binary
geometric remainder constructs powers and sums modulo the monic
harmonic polynomial. It does not invert X−1, so the computation also
works when the harmonic polynomial vanishes at 1.

The resulting exact residue in F_p is computed without constructing
the degree-n polynomial or taking its large Sylvester determinant.
The executable list algorithm uses schoolbook arithmetic, so
computability does not by itself make every high leading digit practical.
A binary Euler check detects a nonsquare after multiplying by the
degree scalar required by the discriminant formula.

## Checked examples and limits

- At degree 49, the root-scale candidates p=11 and p=13 give
  squares. This positively checks the bounded counterexample to the
  *unit-residue* criterion from #346; it is not a Yamamura
  counterexample.
- At degree 29², the checker proves the actual discriminant
  nonsquare at the root-scale p=41 (leading digit 20).
- It also proves the actual discriminant nonsquare for the hard
  degree 7103²=50,452,609, with the **independent** prime 12,613,171
  in the third leading band. The p=7109, leading digit 7097
  proof input of #346 remains independently verified C++ data,
  not a checked high-degree polynomial computation in Lean.
- None of these claims address all remaining prime-square degrees.
  To scale the exact original root-scale residue computation, the
  proof-producing evaluator still needs faster multiplication and
  remainder/determinant algorithms or a compact externally generated
  algebraic certificate.

## Verified dependency sources

| Source | Upstream exact commit | Blob |
|---|---|---|
| BandResultantCompression.lean | #202 528846c1bbd1ff21fc23293dbce721190171aadb | 531f5d5269297903d7335b185c27612a94176405 |
| PAdicBandReduction.lean | #106 e181c43eeee89d9cefc434091d44575d518e43f6 | 6eccea0f241193eee91dc8e907ffbff6c6d29dfc |
| DiscriminantObstructions.lean | #124 a7ee29cfa3b6bdcb0758b0ff7700d795343253bc | 004f8374aa3d16bd959c2d72e75a3dd4b662a004 |

BandResultantIntegration.lean is the exact separately supplied
Lean companion in the #202 strategy note, not a new derivation.
The new files are EuclideanResultant, BandExecutableCertificate,
and BandExecutableExamples.

~~~sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
lake env leanchecker --verbose Yamamura.Research.BandExecutableExamples
~~~

## Complete hard-quarter block for odd roots 6002 through 10000

For a root q in this interval, the inequalities
6·2^k ≤ 4q² < 7·2^k force k=25 and 7095≤q≤7662.
There are exactly 284 odd roots in that window (including composite
roots). The theorem
`HardDyadicOddSquareBlock.nonsquare_of_hard_odd_6002_10000`
formally checks every one, with no primality assumption on q.
This fills the hard-quarter part of the interval after the
#250 root-6001 prefix; it is still not an infinite-coverage theorem.

Each of the 284 witnesses uses leading digit 3. The primes are
checked using the exact `primeCheck_sound` source from #250
(commit 9433882561a1ce327cf8e9e9d10279b20044d177,
blob aa9763b3d10f98de17ce88e6cc6b62dd5523126a).
The eight shards control verification cost without omitting any
row. `check_hard_dyadic_odd_square_block.py` regenerates the exact
Lean sources; its two arithmetic checks use, independently, the
quadratic-ring geometric remainder and the companion-matrix norm.
No Python calculation is trusted by the Lean theorem.

~~~sh
python3 Yamamura/Research/check_hard_dyadic_odd_square_block.py
lake build Yamamura.Research.HardDyadicOddSquareBlock
python3 scripts/verify.py
~~~

## A restriction on the external root-scale search

`RootScaleHarmonicReflection.near_prime_lower_pair` gives a
separate, exact simplification in the root-scale setting of #346.
If p=q+d and d²<p, then the large leading digit is p−2d and
the harmonic sum at 1 reduces to H_(2d−1)(1). At any q-th root x in
any field of characteristic p the reciprocal pair satisfies

    H_m(x) + x^d H_m(x⁻¹)
      = H_(2d−1)(x) + x^d H_(2d−1)(x⁻¹),  m=p−2d.

This controls the twisted sum of a pair, not its product or its
quadratic character. In particular it does not turn an observed
short-offset witness into a universal selection argument.

## Optional Galois replay for the new block

Restore the four companion sources from #117, #132 and #143
(see the exact pins below) in a disposable checkout. Save the
following as `Yamamura/Research/ExternalHardDyadicSymmetricReplay.lean`.

| Source | Exact commit | Blob |
|---|---|---|
| LongPrimeLocalDegree.lean | #143 4e75dae8d30a3fc0026882dd989221b5ca18fc45 | cf9143d2457e6fccc368c911c64f4226a6dcb566 |
| JordanPrimeCycle.lean | #132 f052c6636c8086126981e89080c6bbb47b9a94ee | ee0e59f5ba9b343f3682be45e200343cefa2e1e2 |
| JordanPrimeInterval.lean | #132 f052c6636c8086126981e89080c6bbb47b9a94ee | 38d6e7ba21368be4ab7b44faae498e1a5484bfa5 |
| DiscriminantGaloisBridge.lean | #117 e5a1731966538a1850e8a373952104946b1224af | f14cd97c58f4fe51f23752f08271e06217312967 |

~~~sh
lake build Yamamura.Research.ExternalHardDyadicSymmetricReplay
lake env leanchecker --verbose Yamamura.Research.ExternalHardDyadicSymmetricReplay
~~~

~~~lean
import Yamamura.Research.HardDyadicOddSquareBlock
import Yamamura.Research.LongPrimeLocalDegree
import Yamamura.Research.JordanPrimeCycle
import Yamamura.Research.DiscriminantGaloisBridge

open Polynomial Yamamura Yamamura.Research

private theorem irreducible_large {n : ℕ} (hn : 12 ≤ n) :
    Irreducible (truncatedLog n) := by
  obtain ⟨p, q, hp, hq, hpq, hp1, hp2, hq1, hq2⟩ :=
    JordanPrimeInterval.exists_two_primes_mid n hn
  exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes
    n p q hp hq hpq hp1 hp2 hq1 hq2

private theorem alternating_large {n : ℕ} (hn : 12 ≤ n) :
    DiscriminantGaloisBridge.alternatingRoots (truncatedLog n) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog n)).range := by
  classical
  have hn0 : 0 < n := by omega
  have hd := LongPrimeLocalDegree.truncation_natDegree hn0
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) (irreducible_large hn) (hd.symm ▸ (by omega : 8 ≤ n)) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  have hb' : n < 2*p := hd ▸ hb
  have hf' : p+3 ≤ n := hd ▸ hf
  obtain ⟨x, _, hdegree⟩ :=
    LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb'
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree (truncatedLog n)
    (irreducible_large hn) x hdegree

theorem yamamura_hard_odd_square_6002_10000 {q k : ℕ}
    (hq : Odd q) (hl : 6002≤q) (hh : q≤10000)
    (h1 : 6*2^k≤4*q^2) (h2 : 4*q^2<7*2^k) :
    Nonempty ((truncatedLog (q^2)).Gal ≃* Equiv.Perm (Fin (q^2))) := by
  have h12 : 12≤q^2 := (by decide : 12≤6002^2).trans (Nat.pow_le_pow_left hl 2)
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) (HardDyadicOddSquareBlock.nonsquare_of_hard_odd_6002_10000 hq hl hh h1 h2)
    (alternating_large h12)

#print axioms yamamura_hard_odd_square_6002_10000
~~~

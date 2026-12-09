# Arbitrary-band compression to a small Sylvester resultant

Primary role: formalization, [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), node `target` (exploration). This is a verified algebraic bridge for checking certificates such as the searches in #166/#195, not a verification of those search outputs. It extends the band-specific norm checks in #92/#174. No fixed target, graph, or active-route changes.

For positive odd degree `n`, put `d=n−1` and `G_n=1+X+...+X^d`. Let `p` be prime, `q=p^e`, `e≥1`, and `m=floor(n/q)` with `q≤n<pq`. In the field with `p` elements, set the monic polynomial
`H=m(1+X/2+...+X^(m−1)/m)`. If the cleared integer polynomial reduces to `(cXH)^q`, where `c≠0`, its forward resultant against `G_n` reduces **exactly** to
```text
c^d Res(H, G_n % H).
```
The two Sylvester dimensions in the small determinant are both `m−1`, rather than `n` and `n−1`. Band one correctly uses the empty determinant 1. There is no separability hypothesis, and a zero residue stays zero. A zero residue is not a nonsquare-character certificate; it gives no higher local valuation by itself.

The proof is `compressed_mod_prime`: use the top coefficient of `G_n` to remove the padded rows, Frobenius in the prime field to erase the exponent `q`, and `G_n(0)=1` to remove the root zero. The remainder identity `resultant_modByMonic_small` is stated over **any commutative ring**, not just fields. It does not use division by the leading coefficient of the remainder. The `n` factor in `nonsquare_of_small_resultant` is required for the actual discriminant bridge; the scalar `c^d` is a nonzero square.

## Computing the residue

Use the binary pair `(a,s)=(X^k,1+...+X^(k−1)) mod H`. Doubling sends it to `(a²,s+as)`; an additional bit one multiplies the new first entry by `X` and adds the doubled first entry to the second. Reduce after each product. Thus the number of polynomial steps is logarithmic in `n`, and there is no division by `X−1`. The Lean theorem `fast_geom_remainder` checks this recurrence, not the output of the external script.

Two period rules make factorwise replays possible. If `H | X^T−1`, characteristic `p` gives a period `pT` for the geometric remainder, even with multiplicity or a root at 1. When `H` and `X−1` are coprime, `T` already suffices. Do not use `T` unconditionally: with `H=X−1` and `T=1`, the remainders of the first zero and one terms are 0 and 1, respectively.

## Checks and a concrete Galois-relevant example

- `python3 Yamamura/Research/check_band_resultant_compression.py`, Python 3.12.16 / SymPy 1.14.0: 486 full cleared-resultant comparisons for all odd `3≤n≤101` and all primes `p≤min(n,31)`; 102 higher-band, 19 repeated-root, and 22 zero-resultant observations. The script independently compares its binary recurrence to direct polynomial remainder. In band one it uses the Lean 0×0 determinant convention explicitly rather than the SymPy ordinary resultant of `(1,0)`.
- At `n=(15·7^29+6)^2` (52 digits), which lies in the difficult third dyadic quarter, `p=7,e=60,m=4`. The binary remainder is `−X²−2X` and its norm is 6 mod 7. The standalone Lean proof checks the same norm by evaluating the split factors `(X−3)(X+1)^2`, including the repeated root. The pinned composition below verifies the **actual rational discriminant** is nonsquare at this degree. This replaces a degree-sized calculation with a determinant of size **6×6**.
- Outstanding: a theorem that supplies an admissible nonzero nonsquare residue or a valuation witness for every outstanding prescribed degree. The compression and period identities do not supply the choice of prime or settle the zero cases. A useful next formal step is an executable low-degree coefficient-list checker, so the larger exact searches can be replayed by the Lean kernel without hand-proving each small determinant.

## Replay

Lean and Mathlib 4.36.0. Standalone: `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`.

For the actual discriminant connection, add the following exact dependency snapshots in a **temporary** checkout (not standalone imports):

| PR head | File under `Yamamura/Research/` | Git blob |
| --- | --- | --- |
| #106 `e181c43eeee89d9cefc434091d44575d518e43f6` | `PAdicBandReduction.lean` | `6eccea0f241193eee91dc8e907ffbff6c6d29dfc` |
| #124 `a7ee29cfa3b6bdcb0758b0ff7700d795343253bc` | `DiscriminantObstructions.lean` | `004f8374aa3d16bd959c2d72e75a3dd4b662a004` |

Copy this companion as `Yamamura/Research/BandResultantIntegration.lean` in that temporary checkout and rerun the verifier:

```lean
module
public import Yamamura.Research.BandResultantCompression
public import Yamamura.Research.PAdicBandReduction
public import Yamamura.Research.DiscriminantObstructions
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

namespace Yamamura.Research.BandResultantCompression

open Polynomial

private theorem cleared_shape {p e n : ℕ} [Fact p.Prime] (hp : p.Prime)
    (he : 1 ≤ e) (hlo : p^e ≤ n) (hhi : n < p^(e+1)) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (PAdicBandReduction.clearedTruncatedLog n).map (Int.castRingHom (ZMod p)) =
        (C c * (X * monicBand p (n/p^e)))^(p^e) := by
  let q : ℕ := p^e
  let m : ℕ := n/q
  let u : ZMod p := (PAdicBandReduction.lcmRange n/q : ℕ)
  have hq : 0 < q := pow_pos hp.pos _
  have hm : 0 < m := Nat.div_pos hlo hq
  have hmp : m < p := by
    rw [Nat.div_lt_iff_lt_mul hq]
    simpa only [pow_succ, Nat.mul_comm] using hhi
  have hu : u ≠ 0 := by
    change ((PAdicBandReduction.lcmRange n / p^e : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact PAdicBandReduction.prime_not_dvd_lcmRange_div_pow hp hlo hhi
  have hm0 := nonzero_natCast_of_lt hm hmp
  refine ⟨u/(m : ZMod p), div_ne_zero hu hm0, ?_⟩
  rw [PAdicBandReduction.clearedTruncatedLog_mod_p hp he hlo hhi]
  let H := PAdicBandReduction.harmonicBandPoly p m
  have h1 : C (u/(m : ZMod p)) * (X * monicBand p m) = C u * X * H := by
    change C (u/(m : ZMod p)) * (X * (C (m : ZMod p) * H)) = _
    calc
      _ = (C (u/(m : ZMod p)) * C (m : ZMod p)) * X * H := by ring
      _ = _ := by rw [← C_mul, div_mul_cancel₀ _ hm0]
  change C u * X^q * H.comp (X^q) = (C (u/(m : ZMod p)) * (X * monicBand p m))^q
  rw [h1, band_comp_pow H, mul_pow, mul_pow, ← C_pow, ZMod.pow_card_pow]

/-- A small integer-dimension resultant suffices to prove nonsquareness of the
actual rational discriminant in any leading band, including `p ∣ n` in the
algebraic identity. A zero residue does not give this character witness. -/
theorem discr_not_square_of_band_small {p e n : ℕ} [Fact p.Prime] (hp : p.Prime)
    (he : 1 ≤ e) (hlo : p^e ≤ n) (hhi : n < p^(e+1)) (hn : n % 4 = 1)
    (hw : let m := n/p^e
          let H := monicBand p m
          ¬ IsSquare ((n : ZMod p) *
            H.resultant (fast H n).2 (m-1) (m-1))) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  let q : ℕ := p^e
  let m : ℕ := n/q
  let H := monicBand p m
  have hq : 0 < q := pow_pos hp.pos _
  have hm : 0 < m := Nat.div_pos hlo hq
  have hmp : m < p := by
    rw [Nat.div_lt_iff_lt_mul hq]
    simpa only [pow_succ, Nat.mul_comm] using hhi
  obtain ⟨hmon, hd⟩ := monicBand_monic_degree hm hmp
  change H.Monic at hmon
  change H.natDegree = m-1 at hd
  obtain ⟨c,hc,hred⟩ := cleared_shape hp he hlo hhi
  have hs : 2*((n-1)/2) = n-1 := by omega
  have hN : (H.natDegree+1)*q ≤ n := by
    rw [hd, Nat.sub_add_cancel hm]
    exact Nat.div_mul_le_self _ _
  have hle : H.natDegree ≤ n-1 := by
    rw [hd]
    exact Nat.sub_le_sub_right (Nat.div_le_self _ _) _
  have hG : geom ℤ (n-1) = geomSum n := by
    unfold geom geomSum
    rw [Nat.sub_add_cancel (by omega)]
  have hrem := fast_geom_remainder H hmon (n-1)
  rw [Nat.sub_add_cancel (by omega)] at hrem
  change ¬ IsSquare ((n : ZMod p) * H.resultant (fast H n).2 (m-1) (m-1)) at hw
  rw [hrem, ← hd] at hw
  have h := nonsquare_of_small_resultant ((n-1)/2) e n n H hmon (by simpa only [hs] using hle) hN c hc _ hred
    (by rw [hs]; exact hw)
  rw [hs, hG] at h
  change ¬ IsSquare ((n : ℤ) * intCriticalProduct n) at h
  exact fun hd => h (isSquare_int_of_isSquare_discr_mod_four_one hn hd)

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- A 52-digit square-degree example. The checked Sylvester dimensions are 3
and 3, even though the harmonic polynomial has a repeated root. -/
theorem discr_not_square_large_band_four :
    ¬ IsSquare (Yamamura.truncatedLog ((15*7^29+6)^2)).discr := by
  let n : ℕ := (15*7^29+6)^2
  change ¬ IsSquare (Yamamura.truncatedLog n).discr
  apply discr_not_square_of_band_small (p:=7) (e:=60) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  dsimp only
  rw [show n / 7^60 = 4 by decide, monicBand_seven_four]
  have h := bandFourSeven_small_norm (n-1) (by decide) (by decide)
  rw [show n-1+1=n by decide] at h
  change ¬ IsSquare ((n : ZMod 7) * bandFourSeven.resultant (fast bandFourSeven n).2 3 3)
  rw [h]
  decide

end Yamamura.Research.BandResultantCompression
```

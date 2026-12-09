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

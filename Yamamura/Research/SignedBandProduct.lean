module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.SecondBandCoefficients
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Second-band signs of the full conductor product in every odd degree -/

@[expose] public section
namespace Yamamura.Research.SignedBandProduct

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct

private theorem product_eq (k : ℕ) :
    conductorProduct (2*k+1) =
      (bandGeom ℤ k).resultant (bandIntegral (2*k+1) (bandLCM (2*k+1))) (2*k) (2*k+1) := by
  have hdeg (n : ℕ) : (integralPoly n (denominator n)).natDegree = n := by
    have hn : (denominator n : ℚ) ≠ 0 := by exact_mod_cast denominator_ne_zero n
    rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)),
      map_leastCommonMultiple, natDegree_C_mul hn, TruncatedLogBasic.natDegree_truncatedLog]
  have hs : ∏ d ∈ (2*k+1).divisors.erase 1, (cyclotomic d ℤ).leadingCoeff ≠ 0 := by
    simp [(cyclotomic.monic _ ℤ).leadingCoeff]
  unfold conductorProduct
  rw [← resultant_prod_left _ _ _ _ hs le_rfl, prod_cyclotomic_eq_geom_sum (by omega) ℤ,
    hdeg]
  change (bandGeom ℤ k).resultant _ (bandGeom ℤ k).natDegree (2*k+1) = _
  rw [bandGeom_natDegree]
  rfl

/-- This form keeps zeros and works even if p divides the degree. -/
theorem residue {p n e : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (he : 0 < e) (hl : 2*p^e ≤ n) (hu : n < 3*p^e) (hn : Odd n)
    {d z : ℤ} (h : conductorProduct n = d * z^2) :
    ∃ w : ZMod p, 3 * (2^n+1) = (d : ZMod p) * w^2 := by
  obtain ⟨k, rfl⟩ := hn
  let L := bandLCM (2*k+1)
  have hmax : ¬ p^(e+1) ∣ L := by
    apply prime_pow_not_dvd_bandLCM hp.out (by omega)
    rw [pow_succ, mul_comm (p^e) p]
    exact hu.trans_le (Nat.mul_le_mul_right (p^e) (show 3 ≤ p by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let c : ZMod p := ((L/(2*p^e) : ℕ) : ZMod p)
  have hc : c ≠ 0 := by
    intro hc0
    have hd := (prime_dvd_quotient_iff_not_pow_dvd hp.out
      (dvd_bandLCM (2*k+1) (p^e) (Nat.pow_pos hp.out.pos) (by omega))
      hmax (dvd_bandLCM _ _ (by omega) hl)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hc0)
    exact hd ⟨2, mul_comm _ _⟩
  have hv : (conductorProduct (2*k+1) : ZMod p) =
      c ^ (2*k) * ((2^(2*k+1)+1)/3) := by
    rw [product_eq]
    exact secondBandIntegral_resultant_mod he hl hu (dvd_bandLCM _) hmax h3
  rw [h, Int.cast_mul, Int.cast_pow] at hv
  refine ⟨3 * (z : ZMod p) / c^k, ?_⟩
  rw [div_pow, mul_pow, ← mul_div_assoc, ← mul_assoc, mul_comm (d : ZMod p),
    mul_assoc, hv]
  field_simp
  ring

end Yamamura.Research.SignedBandProduct

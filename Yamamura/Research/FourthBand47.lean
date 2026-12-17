module

public import Yamamura.Research.AllBandConductor
import all Yamamura.Research.BandResultants
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-! # Exact fourth-band detector at 47 -/

@[expose] public section
namespace Yamamura.Research.FourthBand47

open Polynomial AllBandConductor

scoped instance prime47 : Fact (Nat.Prime 47) := ⟨by decide⟩

private def roots47 : Finset (ZMod 47) := {0,5,33,39}

private noncomputable def split47 : (ZMod 47)[X] := ∏ x ∈ roots47, (X - C x)

private theorem expanded :
    split47 = X * (X - C 5) * (X - C 33) * (X - C 39) := by
  unfold split47 roots47
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, C_0, sub_zero]
  ring

private theorem factor : harmonic 47 4 = C 12 * split47 := by
  have h2 : (2 : ZMod 47)⁻¹ = 24 := inv_eq_of_mul_eq_one_right (by decide)
  have h3 : (3 : ZMod 47)⁻¹ = 16 := inv_eq_of_mul_eq_one_right (by decide)
  have h4 : (4 : ZMod 47)⁻¹ = 12 := inv_eq_of_mul_eq_one_right (by decide)
  have ha : (1 : ZMod 47) = -(12*5*33*39) := by decide
  have hb : (24 : ZMod 47) = 12*(5*33+5*39+33*39) := by decide
  have hc : (16 : ZMod 47) = -(12*(5+33+39)) := by decide
  rw [expanded]
  unfold harmonic
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_one,
    inv_one, C_1, one_mul, pow_one]
  change X + C (2 : ZMod 47)⁻¹ * X^2 + C (3 : ZMod 47)⁻¹ * X^3 +
    C (4 : ZMod 47)⁻¹ * X^4 = _
  rw [h2, h3, h4, hb, hc]
  conv_lhs =>
    lhs; lhs; lhs
    rw [← one_mul (X : (ZMod 47)[X]), ← C_1, ha]
  simp only [C_mul, C_add, C_neg]
  ring

private theorem at_one : (harmonic 47 4).eval 1 ≠ 0 := by
  rw [factor, expanded]
  simp only [eval_mul, eval_C, eval_X, eval_sub]
  decide

private theorem value {d : ℕ} (x u : ZMod 47) (hx : x^46 = 1) (hu : (x-1)*u = 1) :
    (geomPoly (ZMod 47) d).eval x = (x^(d%46)-1)*u := by
  have h := congrArg (Polynomial.eval x) (X_sub_one_mul_geomPoly (ZMod 47) d)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at h
  have he : x^d = x^(d%46) := pow_eq_pow_of_modEq (Nat.mod_modEq d 46).symm hx
  rw [← he, ← h, mul_comm (x-1), mul_assoc, hu, mul_one]

private def sample (r : ℕ) : ZMod 47 :=
  ((5^r-1)*12) * ((33^r-1)*25) * ((39^r-1)*26)

private theorem short {d : ℕ} (hd : Odd d) :
    IsSquare (test 47 4 d) ↔ IsSquare (sample (d%46)) := by
  have hm : split47.Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hs : ∏ x ∈ roots47, (X - C x).leadingCoeff ≠ 0 := by simp
  rw [compressed hd (by decide : (12 : ZMod 47) ≠ 0) hm factor
    (by rw [sub_self]; exact dvd_zero _ : split47 ∣ geomPoly (ZMod 47) d - geomPoly (ZMod 47) d)]
  unfold split47
  rw [resultant_prod_left _ _ _ _ hs le_rfl]
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
  unfold roots47
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    ← coeff_zero_eq_eval_zero, coeff_zero_geomPoly _ hd.pos, one_mul,
    value 5 12 (by decide) (by decide), value 33 25 (by decide) (by decide),
    value 39 26 (by decide) (by decide), ← mul_assoc]
  rfl


/-- Seven exceptional classes among the 23 possible root residues. -/
def exceptions : Finset ℕ := {0,1,7,10,13,16,22}

private theorem table : ∀ a : Fin 46, a.val % 2 = 1 →
    sample (a.val^2 % 46) ≠ 0 ∧
    (sample (a.val^2 % 46)^23 = 1 ↔ a.val % 23 ∈ exceptions) := by
  decide +kernel

/-- This classifies the local test, not the global discriminant. -/
theorem classify {m : ℕ} (ho : Odd m) :
    IsSquare (test 47 4 (m^2)) ↔ m % 23 ∈ exceptions := by
  have h : m % 46 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd m (by decide : 2 ∣ 46)]
    exact Nat.odd_iff.mp ho
  have ht := table ⟨m % 46, Nat.mod_lt _ (by decide)⟩ h
  change sample ((m%46)^2 % 46) ≠ 0 ∧
    (sample ((m%46)^2 % 46)^23 = 1 ↔ m%46%23 ∈ exceptions) at ht
  rw [← Nat.pow_mod, Nat.mod_mod_of_dvd m (by decide : 23 ∣ 46)] at ht
  rw [short ho.pow, FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide) ht.1,
    ZMod.card]
  exact ht.2

/-- All sixteen other residue classes work, for every band exponent,
and lifting by an arbitrary power of 47 preserves the witness. -/
theorem symmetric {m e : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (h : Band (m^2) 47 4 e) (hr : m % 23 ∉ exceptions) (a : ℕ) :
    ¬ IsSquare (truncatedLog ((m*47^a)^2)).discr ∧
      Nonempty ((truncatedLog ((m*47^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*47^a)^2))) :=
  h.tower hm ho (by decide) at_one (fun hs => hr ((classify ho).mp hs)) a

end Yamamura.Research.FourthBand47

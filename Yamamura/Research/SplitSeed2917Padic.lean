module

public import Yamamura.Research.SplitSeed2917
import all Yamamura.Research.SplitSeed2917
import all Yamamura.Research.SplitTowerScalar
public import Yamamura.Research.SplitTowerUnitPrecision
import all Yamamura.Research.SplitTowerUnitPrecision
import Mathlib.Tactic.FinCases

public noncomputable section

open Finset
namespace Yamamura.Research.SplitSeed2917Padic

open SplitSeed2917 P37SplitSeed SplitTowerOrbit SplitTowerUnitPrecision

instance : Fact (Nat.Prime 2917) := ⟨prime_2917⟩

private theorem row_facts (i : Fin 81) :
    (SplitSeed2917.lifts[i.val]! : ZMod (2917^2))^81=1 ∧
    SplitSeed2917.evalRow i.val=(harmonicValues[i.val]! : ZMod (2917^2)) ∧
    (harmonicValues[i.val]! : ZMod (2917^2)) ≠ 0 := by
  have h := row_certificate i.val i.isLt
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.2,by
    rw [ne_eq,CharP.cast_eq_zero_iff (ZMod (2917^2)) (2917^2),Nat.dvd_iff_mod_eq_zero]
    exact h.2⟩

private theorem rootResidueInjective :
    Function.Injective (fun i : Fin 81 => (SplitSeed2917.lifts[i.val]! : ZMod 2917)) := by
  intro i j h
  have hn := distinct_residue_roots
  have inj := List.inj_on_of_nodup_map hn
  exact Fin.ext (inj (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt) h)

private theorem residues_ne_zero (i : Fin 81) : (SplitSeed2917.lifts[i.val]! : ZMod 2917)≠0 := by
  revert i
  decide +kernel

theorem existsRoot (i : Fin 81) :
    ∃ w : ℤ_[2917], w^81=1 ∧ PadicInt.toZModPow 2 w=(SplitSeed2917.lifts[i.val]! : ZMod (2917^2)) ∧
      (i=0 → w=1) := by
  by_cases hi : i=0
  · subst i
    exact ⟨1, by simp, by simp [SplitSeed2917.lifts], by simp⟩
  · obtain ⟨w,hw,hz⟩ := lift_unit_root (p := 2917) 81 2 (by decide) (by decide)
      (SplitSeed2917.lifts[i.val]! : ℤ_[2917]) (by rw [map_natCast]; exact residues_ne_zero i)
      (by rw [map_pow,map_natCast]; exact (row_facts i).1)
    exact ⟨w,hw,by simpa using hz,fun h => False.elim (hi h)⟩

def root (i : Fin 81) : ℤ_[2917] := (existsRoot i).choose

theorem root_pow (i : Fin 81) : (root i)^81=1 := (existsRoot i).choose_spec.1

theorem root_redPow (i : Fin 81) :
    PadicInt.toZModPow 2 (root i)=(SplitSeed2917.lifts[i.val]! : ZMod (2917^2)) :=
  (existsRoot i).choose_spec.2.1

theorem root_zero : root 0=1 := (existsRoot 0).choose_spec.2.2 rfl

theorem root_red (i : Fin 81) : PadicInt.toZMod (root i)=(SplitSeed2917.lifts[i.val]! : ZMod 2917) := by
  rw [red_eq_of_redPow_eq (by decide : 0<2) (b := (SplitSeed2917.lifts[i.val]! : ℤ_[2917]))
    (by simpa using root_redPow i),map_natCast]

private theorem inv_redPow (j : Fin 81) :
    PadicInt.toZModPow 2 ((j.val+1 : ℕ) : ℤ_[2917]).inv =
      (((j.val+1 : ℕ) : ZMod (2917^2))⁻¹) := by
  have hnd : ¬2917 ∣ j.val+1 := by
    intro hd
    have h := Nat.le_of_dvd (Nat.succ_pos j.val) hd
    have := j.isLt
    omega
  have hp : Nat.Prime 2917 := prime_2917
  have hcop : (j.val+1).Coprime (2917^2) :=
    ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right 2
  have h1 := congrArg (PadicInt.toZModPow (p := 2917) 2) (padic_nat_mul_inv hnd)
  rw [map_mul,map_natCast,map_one] at h1
  have hc := ZMod.coe_mul_inv_eq_one (j.val+1) hcop
  calc
    _ = (((j.val+1 : ℕ) : ZMod (2917^2))⁻¹) *
        (((j.val+1 : ℕ) : ZMod (2917^2))*PadicInt.toZModPow 2 ((j.val+1 : ℕ):ℤ_[2917]).inv) := by
          rw [← mul_assoc,mul_comm (((j.val+1 : ℕ) : ZMod (2917^2))⁻¹),hc,one_mul]
    _ = _ := by rw [h1,mul_one]

theorem harmonic_redPow (i : Fin 81) :
    PadicInt.toZModPow 2 (SplitTowerScalar.harmonicSeed 81 (root i)) =
      (harmonicValues[i.val]! : ZMod (2917^2)) := by
  rw [SplitTowerScalar.harmonicSeed,map_sum,← (row_facts i).2.1,SplitSeed2917.evalRow]
  refine sum_congr rfl fun j hj => ?_
  rw [map_mul,map_pow,root_redPow,inv_redPow ⟨j,mem_range.mp hj⟩]

theorem harmonic_red (i : Fin 81) :
    PadicInt.toZMod (SplitTowerScalar.harmonicSeed 81 (root i)) =
      (harmonicValues[i.val]! : ZMod 2917) := by
  rw [red_eq_of_redPow_eq (by decide : 0<2) (b := (harmonicValues[i.val]! : ℤ_[2917]))
    (by simpa using harmonic_redPow i),map_natCast]

theorem seedHarmonic_singular (i : Fin 81) :
    PadicInt.toZMod (SplitTowerScalar.harmonicSeed 81 (root i)) = 0 ↔ i=56 := by
  rw [harmonic_red]
  rw [CharP.cast_eq_zero_iff (ZMod 2917) 2917]
  have h : ∀ j : Fin 81, 2917 ∣ harmonicValues[j.val]! ↔ j=56 := by decide +kernel
  exact h i

def seed : Seed 2917 81 where
  positive := by decide
  lt := by decide
  split := by decide
  root := root
  injective := fun i j h => rootResidueInjective (by simpa only [root_red] using congrArg (PadicInt.toZMod (p := 2917)) h)
  root_pow := root_pow
  identity := 0
  identity_eq := root_zero
  identity_unit := fun h => (by decide : (0 : Fin 81) ≠ 56) ((seedHarmonic_singular 0).1 h)
  residue_nonzero := fun i => by rw [root_red]; exact residues_ne_zero i
  nonidentity := fun i hi h => hi (rootResidueInjective (by
    have hz : (PadicInt.toZMod (root 0)) = 1 := by rw [root_zero,map_one]
    simpa only [root_red] using h.trans hz.symm))
  shallow := fun i _ => by rw [harmonic_redPow]; exact (row_facts i).2.2


open scoped Classical

local notation "H" => (fun i => SplitTowerScalar.harmonicSeed 81 (root i))

private theorem singular_divisible : ∃ b : ℤ_[2917], H (56 : Fin 81) = (2917 : ℤ_[2917])*b :=
  (red_zero_iff_dvd _).mp ((seedHarmonic_singular 56).mpr rfl)

def singularUnit : ℤ_[2917] := singular_divisible.choose

theorem singular_factor : H (56 : Fin 81) = (2917 : ℤ_[2917])*singularUnit :=
  singular_divisible.choose_spec

theorem singular_red : PadicInt.toZMod singularUnit = (2547 : ZMod 2917) := by
  have h : PadicInt.toZModPow 2 (H (56 : Fin 81) - (2917 : ℤ_[2917])*2547) = 0 := by
    rw [map_sub,harmonic_redPow]
    have e : harmonicValues[(56 : Fin 81).val]! = 2917*2547 := singular_row_values.2.2
    rw [e,Nat.cast_mul]
    change (2917 : ZMod (2917^2))*2547 -
      PadicInt.toZModPow 2 (((2917 : ℕ) : ℤ_[2917])*((2547 : ℕ) : ℤ_[2917])) = 0
    rw [map_mul,map_natCast,map_natCast]
    rfl
  obtain ⟨c,hc⟩ := (redPow_zero_iff_dvd 2 _).mp h
  rw [singular_factor,← mul_sub,pow_two,mul_assoc] at hc
  have hp : (2917 : ℤ_[2917]) ≠ 0 := by norm_num
  have he := mul_left_cancel₀ hp hc
  apply sub_eq_zero.mp
  change PadicInt.toZMod singularUnit - ((2547 : ℕ) : ZMod 2917) = 0
  rw [← map_natCast (PadicInt.toZMod (p := 2917)),← map_sub]
  exact (red_zero_iff_dvd _).2 ⟨c,he⟩

def padicNormalizedFactor (i : Fin 81) : ℤ_[2917] :=
  if i=0 then 1 else if i=56 then singularUnit else H i

theorem normalized_red (i : Fin 81) :
    PadicInt.toZMod (padicNormalizedFactor i) = normalizedUnitAt i.val := by
  by_cases h0 : i=0
  · subst i
    simp [padicNormalizedFactor,normalizedUnitAt]
  · have h0' : i.val≠0 := fun h => h0 (Fin.ext h)
    by_cases h56 : i=56
    · subst i
      rw [padicNormalizedFactor,ite_eq_right (by decide : (56 : Fin 81) ≠ 0),
        ite_eq_left rfl,singular_red]
      have e : normalizedUnitAt 56=(2547 : ZMod 2917) := by decide +kernel
      exact e.symm
    · have hn : ¬ 2917 ∣ harmonicValues[i.val]! := by
        intro hd
        apply h56
        apply (seedHarmonic_singular i).mp
        rw [harmonic_red,CharP.cast_eq_zero_iff (ZMod 2917) 2917]
        exact hd
      rw [padicNormalizedFactor,ite_eq_right h0,ite_eq_right h56,harmonic_red]
      simp [normalizedUnitAt,h0',hn]

def normalizedSeedProduct : ℤ_[2917] := ∏ i : Fin 81, padicNormalizedFactor i

theorem nonidentity_factor :
    nonidentityHarmonic seed = (2917 : ℤ_[2917])*normalizedSeedProduct := by
  classical
  change (∏ i ∈ (univ : Finset (Fin 81)).erase 0,H i) = _
  have hmem : (56 : Fin 81) ∈ (univ : Finset (Fin 81)).erase 0 := by decide
  have h := mul_prod_erase ((univ : Finset (Fin 81)).erase 0) H hmem
  have hg := mul_prod_erase ((univ : Finset (Fin 81)).erase 0) padicNormalizedFactor hmem
  have h0 := mul_prod_erase (univ : Finset (Fin 81)) padicNormalizedFactor (mem_univ 0)
  have he : (∏ i ∈ ((univ : Finset (Fin 81)).erase 0).erase 56,H i) =
      ∏ i ∈ ((univ : Finset (Fin 81)).erase 0).erase 56,padicNormalizedFactor i := by
    refine prod_congr rfl fun i hi => ?_
    rw [padicNormalizedFactor,ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hi)),
      ite_eq_right (ne_of_mem_erase hi)]
  have hs := singular_factor
  change SplitTowerScalar.harmonicSeed 81 (root 56) = _ at hs
  rw [← h,hs,he,mul_assoc,← show padicNormalizedFactor 56=singularUnit by
    simp [padicNormalizedFactor],hg,normalizedSeedProduct,← h0]
  simp [padicNormalizedFactor]

set_option maxRecDepth 8000 in
theorem seed_product_red :
    PadicInt.toZMod ((81 : ℤ_[2917])*normalizedSeedProduct) = (1160 : ZMod 2917) := by
  rw [map_mul,normalizedSeedProduct,map_prod]
  simp_rw [normalized_red]
  rw [Fin.prod_univ_eq_prod_range]
  have h : PadicInt.toZMod (81 : ℤ_[2917]) = (81 : ZMod 2917) := by
    exact map_natCast (PadicInt.toZMod (p := 2917)) 81
  rw [h]
  exact exact_normalized_unit

end Yamamura.Research.SplitSeed2917Padic

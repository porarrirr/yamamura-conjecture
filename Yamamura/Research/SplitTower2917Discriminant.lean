module

public import Yamamura.Research.SplitTowerSquareClass
public import Yamamura.Research.SplitSeed2917Padic
import all Yamamura.Research.SplitTowerUnitPrecision
import all Yamamura.Research.SplitSeed2917Padic
import Mathlib.FieldTheory.Finite.Basic

public noncomputable section

open Polynomial Finset
open scoped Classical

namespace Yamamura.Research.SplitTower2917Discriminant

open SplitTowerOrbit SplitTowerDiscriminant SplitTowerUnitPrecision SplitTowerSquareClass
open SplitSeed2917Padic

local notation "Q" => ℚ_[2917]
local notation "P" => (2917 : Q)

private theorem residue_nonsquare : ¬ IsSquare (1160 : ZMod 2917) := by
  rintro ⟨a,ha⟩
  have hn : a≠0 := by
    intro h
    have h' : (1160 : ZMod 2917) ≠ 0 := by decide +kernel
    exact h' (by simpa [h] using ha)
  have hh := ZMod.pow_card_sub_one_eq_one hn
  have he := SplitSeed2917.normalized_unit_euler
  rw [ha,← pow_two,← pow_mul] at he
  change a^(2917-1) = -1 at he
  exact (by decide +kernel : (1 : ZMod 2917) ≠ -1) (hh.symm.trans he)

private theorem not_square_of_reduction (z : ℤ_[2917])
    (h : ¬ IsSquare (PadicInt.toZMod z)) : ¬ IsSquare (z : Q) := by
  rintro ⟨a,ha⟩
  have haint : ‖a‖ ≤ 1 := by
    have hh := PadicInt.norm_le_one z
    rw [← PadicInt.norm_coe,ha,norm_mul] at hh
    by_contra! hlt
    nlinarith [norm_nonneg a]
  let b : ℤ_[2917] := ⟨a,haint⟩
  have hab : z=b*b := Subtype.ext ha
  apply h
  rw [hab,map_mul]
  exact IsSquare.mul_self _

private theorem normalized_product_nonsquare :
    ¬ IsSquare ((81 : Q)*(normalizedSeedProduct : Q)) := by
  have h := not_square_of_reduction ((81 : ℤ_[2917])*normalizedSeedProduct)
    (by rw [seed_product_red]; exact residue_nonsquare)
  change ¬ IsSquare (((81 : ℤ_[2917]) : Q)*(normalizedSeedProduct : Q))
  simpa only [PadicInt.coe_mul] using h

private theorem exceptional_count : exceptionalCount seed = 1 := by
  have h : ((univ : Finset (Fin 81)).filter (fun i =>
    PadicInt.toZMod (SplitTowerScalar.harmonicSeed 81 (seed.root i))=0)) = {56} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact seedHarmonic_singular i
  change ((univ : Finset (Fin 81)).filter _).card=1
  rw [h,card_singleton]

private theorem degree_mod4 (r : ℕ) : (81*2917^r)%4=1 := by
  rw [Nat.mul_mod,Nat.pow_mod]
  simp

/-- The odd-exponent obstruction is in the local unit, not in the
parity of the valuation. The finite residue 1160 obstructs every odd r. -/
theorem nonsquare_padic_of_odd (r : ℕ) (hr : 2≤r) (ho : Odd r) :
    ¬ IsSquare (((Yamamura.truncatedLog (81*2917^r)).discr : ℚ) : Q) := by
  let N : ℕ := 81*2917^r
  let U : Q := (normalizedSeedProduct : Q)
  let Δ : Q := (((Yamamura.truncatedLog N).discr : ℚ) : Q)
  have hp : P ≠ 0 := by norm_num
  have hNodd : Odd N := (by decide : Odd 81).mul ((by decide : Odd 2917).pow (n := r))
  obtain ⟨a,ha⟩ : Odd (r*(N-2)) := by
    apply ho.mul
    obtain ⟨j,hj⟩ := hNodd
    have hn : 2≤N := by
      dsimp [N]
      have : 0<2917^r := pow_pos (by decide) _
      omega
    refine ⟨j-1,?_⟩
    omega
  obtain ⟨x,hx,he⟩ := discriminant_squareClass_split_shallow seed (by decide) r hr (degree_mod4 r)
  change Δ = x*x*((81 : Q)*P^(-((r*(N-2) : ℕ):ℤ))*(nonidentityHarmonic seed : Q)) at he
  have hB : (nonidentityHarmonic seed : Q)=P*U := by
    rw [nonidentity_factor,PadicInt.coe_mul]
    rfl
  have hpower : P^(-((r*(N-2) : ℕ):ℤ))*P = (P^(-(a : ℤ)))^2 := by
    nth_rw 2 [← zpow_one P]
    rw [← zpow_add₀ hp,← zpow_natCast (P^(-(a : ℤ))) 2,← zpow_mul]
    congr 1
    rw [ha]
    push_cast
    ring
  let y := x*P^(-(a : ℤ))
  have heq : Δ = y*y*((81 : Q)*U) := by
    rw [he,hB]
    calc
      _ = x*x * (P^(-((r*(N-2) : ℕ):ℤ))*P) * ((81 : Q)*U) := by ring
      _ = _ := by rw [hpower]; unfold y; ring
  have hy : y*y≠0 := mul_ne_zero (mul_ne_zero hx (zpow_ne_zero _ hp))
    (mul_ne_zero hx (zpow_ne_zero _ hp))
  intro hsq
  change IsSquare Δ at hsq
  apply normalized_product_nonsquare
  have h := hsq.div (IsSquare.mul_self y)
  simpa only [heq,mul_div_cancel_left₀ _ hy] using h

/-- An unconditional nonsquare rational discriminant for every exponent r ≥ 2. -/
theorem nonsquare (r : ℕ) (hr : 2≤r) :
    ¬ IsSquare ((Yamamura.truncatedLog (81*2917^r)).discr) := by
  rcases Nat.even_or_odd r with he|ho
  · obtain ⟨k,hk⟩ := he
    have heq : r=2*k := by omega
    rw [heq]
    apply nonsquare_of_even_exponent_odd_exceptional seed (by decide) k (by omega)
    rw [exceptional_count]
    decide
  · intro h
    exact nonsquare_padic_of_odd r hr ho (h.map (Rat.castHom Q))

end Yamamura.Research.SplitTower2917Discriminant

module

public import Yamamura.Research.SecondBandCoefficients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! An infinite odd-square specialization of the second-band criterion of #63. -/

@[expose] public section

namespace Yamamura

open Polynomial


private local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem secondBand19_character_of_mod {n : ℕ} (hn : n % 18 = 13) :
    ¬ IsSquare (((2 : ZMod 19)^n+1)/(3 : ZMod 19)) := by
  have hn' : n = 18*(n/18)+13 := by omega
  have hpow : (2 : ZMod 19)^n = 3 := by
    conv_lhs => rw [hn', pow_add, pow_mul]
    rw [show (2 : ZMod 19)^18 = 1 by decide, one_pow, one_mul]
    decide
  rw [hpow]
  have hq : ((3+1 : ZMod 19)/(3 : ZMod 19)) = 14 := by
    apply (div_eq_iff (by decide : (3 : ZMod 19) ≠ 0)).mpr
    decide
  rw [hq]
  exact fun h => (show ¬ ∃ x : ZMod 19, 14 = x*x by decide) h

/-- The integer root of the `k`th degree: `(3 * 361^(k+1) + 11)/2`. -/
def bandTower19Root (k : ℕ) : ℕ := 2 * (27*(361^(k+1)/36)+3) + 1

/-- The corresponding half-index. Its degree `2*m+1` is an odd square. -/
def bandTower19Index (k : ℕ) : ℕ :=
  2 * (27*(361^(k+1)/36)+3) * (27*(361^(k+1)/36)+4)

theorem bandTower19_square (k : ℕ) :
    bandTower19Root k ^ 2 = 2*bandTower19Index k+1 := by
  unfold bandTower19Root bandTower19Index
  ring

theorem bandTower19_index_even (k : ℕ) : Even (bandTower19Index k) := by
  refine ⟨(27*(361^(k+1)/36)+3)*(27*(361^(k+1)/36)+4), ?_⟩
  unfold bandTower19Index
  ring

private theorem bandTower19_pow (k : ℕ) :
    (361 : ℕ)^(k+1) = 36*(361^(k+1)/36)+1 := by
  have hq : (361 : ℕ)^(k+1) % 36 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega

theorem bandTower19_root_formula (k : ℕ) :
    2 * bandTower19Root k = 3 * 361^(k+1) + 11 := by
  have h := bandTower19_pow k
  unfold bandTower19Root
  omega

theorem bandTower19_residue (k : ℕ) : (2*bandTower19Index k+1) % 18 = 13 := by
  rw [← bandTower19_square]
  let u := 361^(k+1)/36
  have h : bandTower19Root k^2 = 18*(162*u^2+42*u+2)+13 := by
    change (2*(27*u+3)+1)^2 = _
    ring
  omega

theorem bandTower19_bounds (k : ℕ) :
    2*19^(4*(k+1)) ≤ 2*bandTower19Index k+1 ∧
      2*bandTower19Index k+1 < 3*19^(4*(k+1)) := by
  let q : ℕ := 361^(k+1)
  let s := bandTower19Root k
  have hq : 361 ≤ q := by
    have h := Nat.one_le_pow k 361 (by decide)
    unfold q
    rw [pow_succ]
    omega
  have hr : 2*s = 3*q+11 := bandTower19_root_formula k
  have hL : 3*q ≤ 2*s := by omega
  have hU : 3*s ≤ 5*q := by omega
  have hL2 := Nat.pow_le_pow_left hL 2
  have hU2 := Nat.pow_le_pow_left hU 2
  have hq2 : 0 < q^2 := Nat.pow_pos (by omega)
  have hl : 9*q^2 ≤ 4*s^2 := by simpa [mul_pow] using hL2
  have hu : 9*s^2 ≤ 25*q^2 := by simpa [mul_pow] using hU2
  have hp : q^2 = 19^(4*(k+1)) := by
    unfold q
    rw [show (361 : ℕ) = 19^2 by decide, ← pow_mul, ← pow_mul]
    congr 1
    omega
  rw [← hp, ← bandTower19_square]
  change 2*q^2 ≤ s^2 ∧ s^2 < 3*q^2
  omega

theorem bandTower19_strictMono : StrictMono (fun k => 2*bandTower19Index k+1) := by
  intro i j hij
  have hij' : i+1 < j+1 := Nat.succ_lt_succ hij
  have hpow : (361 : ℕ)^(i+1) < 361^(j+1) := Nat.pow_lt_pow_right (by decide) hij'
  have hi := bandTower19_root_formula i
  have hj := bandTower19_root_formula j
  change 2*bandTower19Index i+1 < 2*bandTower19Index j+1
  rw [← bandTower19_square, ← bandTower19_square]
  exact Nat.pow_lt_pow_left (by omega) (by decide)

/-- An infinite family of integer second-band certificates, with a single prime. -/
theorem bandTower19_resultant_not_isSquare (k : ℕ) :
    ¬ IsSquare ((bandGeom ℤ (bandTower19Index k)).resultant
      (bandIntegral (2*bandTower19Index k+1) (bandLCM (2*bandTower19Index k+1)))
      (2*bandTower19Index k) (2*bandTower19Index k+1)) := by
  have hb := bandTower19_bounds k
  exact secondBandLCM_resultant_not_isSquare (p:=19) (e:=4*(k+1))
    (by omega) (by decide) hb.1 hb.2 (by decide)
    (secondBand19_character_of_mod (bandTower19_residue k))

/-- For the same tower, the actual discriminants are nonsquares once the
standard structural identities for the truncated logarithm are supplied. -/
theorem bandTower19_discr_not_isSquare (k : ℕ)
    (hd : (truncatedLog (2*bandTower19Index k+1)).natDegree = 2*bandTower19Index k+1)
    (hl : (truncatedLog (2*bandTower19Index k+1)).leadingCoeff =
      1 / ((2*bandTower19Index k+1 : ℕ) : ℚ))
    (hder : (truncatedLog (2*bandTower19Index k+1)).derivative =
      bandGeom ℚ (bandTower19Index k)) :
    ¬ IsSquare (truncatedLog (2*bandTower19Index k+1)).discr :=
  truncatedLog_square_discr_not_isSquare (bandTower19_square k) (bandTower19_index_even k)
    hd hl hder (bandTower19_resultant_not_isSquare k)


theorem bandTower19_degrees_infinite :
    (Set.range (fun k => 2*bandTower19Index k+1)).Infinite :=
  Set.infinite_range_of_injective bandTower19_strictMono.injective

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- A 226-digit tower degree in the dyadic band not excluded by the mod-8 test. -/
theorem bandTower19_hard_example :
    let n := 2*bandTower19Index 43+1
    10^225 ≤ n ∧ n < 10^226 ∧
      2^748 ≤ n ∧ n < 2^749 ∧ 3*2^748 ≤ 2*n ∧ 4*n < 7*2^748 := by decide

end Yamamura

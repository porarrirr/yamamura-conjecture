module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.FractionalBandProjection

/-- The modular exponent remainder belongs to the precise residue class used in the projection. -/
theorem projection_residue (k p l j i : ℤ) (h : k*j = i+l*p) :
    i ≡ -(l*p) [ZMOD k] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-j, ?_⟩
  linarith

/-- The exponent of the selected coefficient plus its row shift equals the original exponent. -/
theorem projection_exponent (k p l j i i₀ u v : ℤ) (hk : k ≠ 0)
    (h : k*j = i+l*p) (hi : i = i₀+k*u) (hv : k*v = l*p+i₀) :
    j = u+v := by
  apply mul_left_cancel₀ hk
  rw [mul_add]
  linarith

/-- In characteristic p the new denominator is exactly k times the old reciprocal. -/
theorem projection_weight {p : ℕ} [Fact (Nat.Prime p)]
    (k j i : ZMod p) (hk : k ≠ 0) (hj : j ≠ 0) (h : k*j=i) :
    k*i⁻¹=j⁻¹ := by
  subst i
  field_simp

/-- Exactly the rows 0,...,c-1 occur before the fractional edge, including a potential row endpoint. -/
theorem projection_window (k p c j l i : ℤ) (hi : 0 < i) (hip : i < p)
    (h : k*j = i+l*p) : k*j < c*p ↔ l<c := by
  constructor
  · intro hlt
    by_contra! hc
    have hp : 0 ≤ p := by omega
    have hz := mul_le_mul_of_nonneg_right hc hp
    linarith
  · intro hlt
    have hz := mul_le_mul_of_nonneg_right (show l+1≤c by omega) (show 0≤p by omega)
    nlinarith only [h, hip, hz]

def powModFuel (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, e => if e=0 then 1%m else
      (powModFuel b m f (e/2)^2 * b^(e%2))%m

theorem powModFuel_correct (b m f e : ℕ) (h : e<2^f) :
    powModFuel b m f e = b^e%m := by
  induction f generalizing e with
  | zero =>
    have he : e=0 := by simpa using h
    subst e
    rfl
  | succ f ih =>
    by_cases he : e=0
    · subst e
      simp [powModFuel]
    have hf : e/2<2^f := by
      rw [pow_succ] at h
      omega
    rw [powModFuel, ite_eq_right he, ih _ hf]
    calc
      _ = (((b^(e/2)%m)^2%m) * b^(e%2))%m := (Nat.mod_mul_mod ..).symm
      _ = _ := by
        rw [← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
          show e/2 * 2 + e%2 = e by omega]

set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2500000

def p₄₄ : Nat := 56735772142265667739
def r₄₄ : Nat := 28377365027182895940
def n₄₄ : Nat := 3^44

theorem third_quartile_44 :
    6 * 2^69 ≤ 4*n₄₄ ∧ 4*n₄₄ < 7 * 2^69 := by decide

theorem fractional_edge_44 :
    p₄₄ = 14 * 3^39 + 1 ∧ n₄₄/p₄₄ = 17 ∧
    n₄₄%p₄₄ = 5*p₄₄/14-17 := by decide

theorem torsion_control_44 : powModFuel r₄₄ p₄₄ 80 n₄₄ = 1 := by decide

theorem angular_euler_44 :
    powModFuel 50256283052244117650 p₄₄ 80 ((p₄₄-1)/2) = p₄₄-1 := by decide

def p₂₀₈ : Nat := 32*3^204+1
def n₂₀₈ : Nat := 3^208
def u₂₀₈ : Nat :=
  109304734739130838638321577877491373918727277490573191893697368933085681434705547786041362563329393
def a₂₀₈ : Nat :=
  279545184052131722383028490866015224708409303229418076600993025073142458581875672940615411947776582

theorem large_band_controls :
    6*2^329 ≤ 4*n₂₀₈ ∧ 4*n₂₀₈ < 7*2^329 ∧
    n₂₀₈/p₂₀₈ = 2 ∧ n₂₀₈%p₂₀₈ = 17*p₂₀₈/32-2 ∧
    powModFuel (p₂₀₈-2) p₂₀₈ 340 n₂₀₈ = 1 ∧
    (3*a₂₀₈+n₂₀₈^2*u₂₀₈)%p₂₀₈=0 ∧
    powModFuel a₂₀₈ p₂₀₈ 340 ((p₂₀₈-1)/2)=p₂₀₈-1 ∧
    (n₂₀₈-2)%2=1 := by decide

theorem large_lucas_checks :
    powModFuel 5 p₂₀₈ 340 (p₂₀₈-1) = 1 ∧
    powModFuel 5 p₂₀₈ 340 ((p₂₀₈-1)/2) ≠ 1 ∧
    powModFuel 5 p₂₀₈ 340 ((p₂₀₈-1)/3) ≠ 1 ∧
    (p₂₀₈-1)=2^5*3^204 := by decide

end Yamamura.Research.FractionalBandProjection

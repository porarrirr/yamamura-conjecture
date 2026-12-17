module

public import Yamamura.Research.Band3Inert
import all Yamamura.Research.BandResultants
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Third-band detection with a shift of order three

A scalar period can leave a nontrivial cube root on a conjugate pair.
The two resulting traces solve the same quadratic over the prime field.
-/

@[expose] public section
namespace Yamamura.Research.OddSquare.ThirdBandCubicTrace

variable {p n h u m e : ℕ}

/-- The shift count is nonzero modulo three. -/
def Shift (n h : ℕ) : Prop := ∃ u : ℕ, ¬ 3 ∣ u ∧ n = 1 + h*u

/-- A condition on two scalars, independent of the exponent or band height. -/
def Negative (p : ℕ) : Prop :=
  ∀ y : ZMod p, y^2 - 3*y - 27 = 0 → ¬ IsSquare (11*(8-y))

private theorem cube_pair {F : Type*} [Field F] {x y : F} (hs : x+y = -1)
    (hm : x*y = 1) (hu : ¬ 3 ∣ u) : x^u + y^u = -1 := by
  have hx : x^2 = y := by linear_combination x*hs - hm - hs
  have hy : y^2 = x := by linear_combination y*hs - hm - hs
  have hx3 : x^3 = 1 := by rw [pow_succ, hx, mul_comm, hm]
  have hy3 : y^3 = 1 := by rw [pow_succ, hy, hm]
  have hmod : u%3 = 1 ∨ u%3 = 2 := by omega
  rw [← Nat.mod_add_div u 3, pow_add, pow_add, pow_mul, pow_mul, hx3, hy3,
    one_pow, mul_one, mul_one]
  rcases hmod with ht | ht
  · rwa [ht, pow_one, pow_one]
  · rwa [ht, hx, hy, add_comm]

private theorem shifted {F : Type*} [Field F] {A B x y : F}
    (hs : A+B = -3) (hm : A*B = 12) (hp : x+y = -1) (hq : x*y = 1) :
    (A*x+B*y)^2 - 3*(A*x+B*y) - 27 = 0 := by
  have hi : (A*x+B*y)^2 - (A+B)*(x+y)*(A*x+B*y) +
      ((A+B)^2-4*(A*B))*(x*y) + A*B*(x+y)^2 = 0 := by ring
  rw [hs, hm, hp, hq] at hi
  linear_combination hi

private theorem roots [Fact p.Prime] (hp : 13 < p) :
    ∃ A B : AlgebraicClosure (ZMod p), A+B = -3 ∧ A*B = 12 := by
  let F := AlgebraicClosure (ZMod p)
  have h2 : (2 : F) ≠ 0 := by
    change ((2 : ℕ) : F) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-39 : F) (by decide : 0 < 2)
  refine ⟨(-3+z)/2,(-3-z)/2, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination -hz

private theorem scalar [Fact p.Prime] (ht : p-1 ∣ h) {x : ZMod p}
    (hx : x ≠ 0) : x^h = 1 := by
  obtain ⟨t, rfl⟩ := ht
  rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]

private theorem small [Fact p.Prime] {a : ℕ} (ha : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha hap

/-- Both orientations, including ramification at p, use one quadratic. -/
theorem trace [Fact p.Prime] (hp : 13 < p) (ht : p-1 ∣ h)
    (hl : (lucas3 h : ZMod p) = -1) (hs : Shift n h) :
    (lucas3 n : ZMod p)^2 - 3*(lucas3 n : ZMod p) - 27 = 0 := by
  let F := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) F
  obtain ⟨A,B,hsum,hmul⟩ := roots hp
  have hpw : A^h*B^h = 1 := by
    rw [← mul_pow, hmul]
    have h12 : (12 : ZMod p) ≠ 0 := small (a := 12) (by decide) (by omega)
    simpa only [map_pow, map_ofNat, map_one] using congrArg f (scalar ht h12)
  have hsum' : A^h+B^h = -1 := by
    rw [← (third_trace hsum hmul h).1]
    simpa only [map_intCast, map_neg, map_one] using congrArg f hl
  obtain ⟨u,hu,rfl⟩ := hs
  apply f.injective
  rw [map_sub, map_sub, map_mul, map_pow, map_intCast, map_ofNat, map_ofNat, map_zero,
    (third_trace hsum hmul (1+h*u)).1, pow_add, pow_add, pow_one, pow_one,
    pow_mul A, pow_mul B]
  exact shifted hsum hmul (cube_pair hsum' hpw hu) (by rw [← mul_pow, hpw, one_pow])


/-- The scalar test gives 9, while the two traces select negative units
in the third band. The two size intervals do not apply simultaneously. -/
theorem detects (hp : p.Prime) (h13 : 13 < p) (he : 0 < e)
    (hlo : 3*p^e ≤ m^2) (hhi : m^2 < 4*p^e)
    (ht : p-1 ∣ h) (hl : (lucas3 h : ZMod p) = -1)
    (hn : Negative p) (hs : Shift (m^2) h) :
    3*((2 : ZMod p)^(m^2)+1) = 9 ∧ ThirdDetects m p := by
  let : Fact p.Prime := ⟨hp⟩
  have reduce (x : ZMod p) (hx : x ≠ 0) : x^(m^2) = x := by
    obtain ⟨u,_,hu⟩ := hs
    rw [hu, pow_add, pow_one, pow_mul, scalar ht hx, one_pow, mul_one]
  have h2 : (2 : ZMod p) ≠ 0 := small (a := 2) (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := small (a := 6) (by decide) (by omega)
  constructor
  · rw [reduce _ h2]
    ring
  · apply third_of_lucas hp (by omega) he hlo hhi
    rw [reduce _ h6, reduce _ h2, show (6 : ZMod p)+2 = 8 by ring]
    exact hn _ (trace h13 ht hl hs)

private theorem Shift.lift (hs : Shift n h) (hp : 3*h ∣ p^2-1) (h0 : 0 < p) :
    Shift (n*p^2) h := by
  obtain ⟨u,hu,he⟩ := hs
  obtain ⟨j,hj⟩ := hp
  have heq : p^2 = 1+3*h*j := by have : 0 < p^2 := Nat.pow_pos h0; omega
  refine ⟨u+3*(n*j), by omega, ?_⟩
  rw [heq, he]
  ring

/-- This includes every positive layer, where p divides the new root. -/
theorem tower (hp : p.Prime) (h13 : 13 < p) (hm : 3 ≤ m) (ho : Odd m) (he : 0 < e)
    (hlo : 3*p^e ≤ m^2) (hhi : m^2 < 4*p^e)
    (ht : p-1 ∣ h) (hw : 3*h ∣ p^2-1)
    (hl : (lucas3 h : ZMod p) = -1) (hn : Negative p) (hs : Shift (m^2) h) (a : ℕ) :
    ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
    Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  have hshift (i : ℕ) : Shift ((m*p^i)^2) h := by
    induction i with
    | zero => simpa using hs
    | succ i ih =>
      rw [pow_succ p i, ← mul_assoc, mul_pow]
      exact ih.lift hw hp.pos
  have hl' : 3*p^(e+a*2) ≤ (m*p^a)^2 := by
    rw [pow_add, ← mul_assoc, mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_right _ hlo
  have hh' : (m*p^a)^2 < 4*p^(e+a*2) := by
    rw [pow_add, ← mul_assoc, mul_pow, ← pow_mul]
    exact Nat.mul_lt_mul_of_pos_right hhi (pow_pos hp.pos _)
  have hd := (detects hp h13 (by omega) hl' hh' ht hl hn (hshift a)).2
  have hm' := hm.trans (Nat.le_mul_of_pos_right m (pow_pos hp.pos a))
  have ho' := Nat.odd_iff.mp (ho.mul ((hp.odd_of_ne_two (by omega)).pow (n := a)))
  exact ⟨hd.nonsquare ho', hd.symmetric hm' ho'⟩

private theorem negative23 : Negative 23 := by
  have aux : ∀ y x : ZMod 23, y^2 - 3*y - 27 = 0 → 11*(8-y) ≠ x*x := by
    decide +kernel
  rintro y hy ⟨x,hx⟩
  exact aux y x hy hx

/-- An odd multiple of 3 in the open third quarter above the verified
prefix. In particular no half-period with p > 3 can give this shift. -/
theorem example23 (a : ℕ) :
    ¬ IsSquare (truncatedLog ((2568543*23^a)^2)).discr ∧
    Nonempty ((truncatedLog ((2568543*23^a)^2)).Gal ≃*
      Equiv.Perm (Fin ((2568543*23^a)^2))) :=
  tower (e := 9) (h := 176) (by decide) (by decide) (by decide)
    (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) negative23
    ⟨37485301948, by decide, by decide⟩ a

end Yamamura.Research.OddSquare.ThirdBandCubicTrace

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.ReciprocalNewtonEscape

theorem weighted_choose (i j : ℕ) :
    (i+1).choose (j+1) * (j+1) = (i+1) * i.choose j := by
  have a := Nat.choose_succ_right_eq (i+1) j
  have b := Nat.choose_mul_succ_eq i j
  calc
    (i+1).choose (j+1) * (j+1) = (i+1).choose j * (i+1-j) := a
    _ = i.choose j * (i+1) := b.symm
    _ = _ := by rw [Nat.mul_comm]

theorem second_degree_weight (j k : ℕ) (hj : 3 ≤ j) (hk : 2^k ≤ j) :
    k+2 ≤ j := by
  have lower (t : ℕ) : t+4 ≤ 2^(t+2) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t+1+2=(t+2)+1 by omega, pow_succ]
      omega
  by_cases hs : k≤1
  · omega
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, k=t+2 := ⟨k-2, by omega⟩
    rw [ht] at hk ⊢
    exact le_trans (lower t) hk

def lowerNext (d : ℚ) : ℚ := if d<1 then 2*d else d+1

def lowerDepth : ℕ → ℚ → ℚ
  | 0,d => d
  | n+1,d => lowerDepth n (lowerNext d)

theorem remains_deep (n : ℕ) (d : ℚ) (h : 1<d) : 1<lowerDepth n d := by
  induction n generalizing d with
  | zero => exact h
  | succ n ih =>
    rw [lowerDepth]
    apply ih
    rw [lowerNext, ite_eq_right (not_lt_of_ge (le_of_lt h))]
    linarith

theorem reaches_deep (n : ℕ) (d : ℚ) (h : 1<(2:ℚ)^n*d) :
    1<lowerDepth n d := by
  induction n generalizing d with
  | zero => simpa [lowerDepth] using h
  | succ n ih =>
    rw [lowerDepth]
    by_cases hd : d<1
    · apply ih
      rw [lowerNext, ite_eq_left hd]
      rw [pow_succ] at h
      nlinarith only [h]
    · apply remains_deep
      rw [lowerNext, ite_eq_right hd]
      linarith

theorem same_deep_coordinate_contradiction {ι : Type*}
    (root : ι → Prop) (depth : ι → ℚ) (a b : ι)
    (hu : ∀ x y, root x → root y → 1 < depth x → 1 < depth y →
        depth x = depth y)
    (ha : root a) (hb : root b) (hda : 1 < depth a)
    (hstrict : depth a < depth b) : False :=
  (ne_of_lt hstrict) (hu a b ha hb hda (lt_trans hda hstrict))

theorem nonunit_grows_past_cap (d g h : ℚ)
    (hg : 0<g) (hl : 1≤g*d) (hc : h<g) : h<g*g*d := by
  calc
    h<g := hc
    _ = g*1 := by ring
    _ ≤ g*(g*d) := mul_le_mul_of_nonneg_left hl (le_of_lt hg)
    _ = _ := by ring

end Yamamura.Research.ReciprocalNewtonEscape


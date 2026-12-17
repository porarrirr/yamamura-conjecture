module

public import Yamamura.Research.OddSquareCriterion
import all Yamamura.Research.OddSquareLift

/-!
# Consecutive windows of odd square degrees

The lifting test need not return to a singleton. Once the modulus reaches the
upper endpoint it suffices to exclude the final list from the actual interval.
-/

namespace Yamamura.Research.OddSquare.Consecutive
open Lift

private def excludes (lo hi t : ℕ) (S : List ℕ) : List Lift.Step → Bool
  | [] => hi ≤ t && S.all (fun a => a < lo || hi ≤ a)
  | w :: rest => Lift.next lo hi t S w && excludes lo hi (t*w.1) w.2.2 rest

private theorem excludes_sound {m lo hi : ℕ} (hl : lo ≤ m^2) (hu : m^2 < hi)
    (hno : ∀ p, ¬ Detects m p) (steps : List Lift.Step)
    {t : ℕ} {S : List ℕ} (hs : m^2 % t ∈ S)
    (h : excludes lo hi t S steps = true) : False := by
  induction steps generalizing t S with
  | nil =>
    simp only [excludes, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rw [Nat.mod_eq_of_lt (hu.trans_le h.1)] at hs
    exact (h.2 _ hs).elim (not_lt_of_ge hl) (not_le_of_gt hu)
  | cons w rest ih =>
    obtain ⟨r,rows,out⟩ := w
    rw [excludes, Bool.and_eq_true] at h
    exact ih (Lift.next_sound hl hu hno hs h.1) h.2

private def Covered (k : ℕ) : Prop :=
  ∀ m : ℕ, m % 2 = 1 → 6 * 2^k ≤ m^2 → m^2 < 7 * 2^k → ∃ p, Detects m p

private theorem window (k : ℕ) (steps : List Lift.Step)
    (h : excludes (6 * 2^k) (7 * 2^k) 8 [1] steps = true) : Covered k := by
  intro m ho hl hu
  by_contra! hno
  have h8 : m^2 % 8 = 1 := by
    have hh : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases hh with e | e | e | e <;> rw [e]
  exact excludes_sound hl hu hno steps (S := [1]) (by simpa using h8) h

end Yamamura.Research.OddSquare.Consecutive

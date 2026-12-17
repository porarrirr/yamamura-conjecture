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

/-- Compute the list once in order, avoiding a scan of the whole output
for each rejected lift. -/
private def fast (lo hi t : ℕ) (S : List ℕ) (w : Lift.Step) : Bool :=
  let (r, rows, out) := w
  (r == 2 || Lift.prime r) && rows.all (Lift.valid lo hi (t*r)) &&
    (S.flatMap fun a => ((List.range r).map (fun j => a + t*j)).filter fun b =>
      !((r != 2 && Lift.negative r b) || rows.any (Lift.cuts b))) == out

private theorem next_of_fast {lo hi t : ℕ} {S : List ℕ} {w : Lift.Step}
    (h : fast lo hi t S w = true) : Lift.next lo hi t S w = true := by
  obtain ⟨r,rows,out⟩ := w
  simp only [fast, Lift.next, Bool.and_eq_true, beq_iff_eq] at h ⊢
  refine ⟨h.1, List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun j hj => ?_⟩
  let b := a + t*j
  simp only [Bool.or_eq_true, List.contains_iff_mem]
  by_cases hx : ((r != 2 && Lift.negative r b) || rows.any (Lift.cuts b)) = true
  · rw [Bool.or_eq_true] at hx
    exact hx.elim (fun e => .inl (.inr e)) Or.inr
  refine Or.inl (Or.inl ?_)
  rw [← h.2, List.mem_flatMap]
  refine ⟨a, ha, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩⟩
  change (!((r != 2 && Lift.negative r b) || rows.any (Lift.cuts b))) = true
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr hx

private def excludes (lo hi t : ℕ) (S : List ℕ) : List Lift.Step → Bool
  | [] => hi ≤ t && S.all (fun a => a < lo || hi ≤ a)
  | w :: rest => fast lo hi t S w && excludes lo hi (t*w.1) w.2.2 rest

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
    exact ih (Lift.next_sound hl hu hno hs (next_of_fast h.1)) h.2

private def part (lo hi t : ℕ) (S : List ℕ) : List Lift.Step → Bool
  | [] => true
  | w :: rest => fast lo hi t S w && part lo hi (t*w.1) w.2.2 rest

private def advance (t : ℕ) (S : List ℕ) : List Lift.Step → ℕ × List ℕ
  | [] => (t, S)
  | w :: rest => advance (t*w.1) w.2.2 rest

/-- Run the kernel checks for two pieces separately, retaining the state
at the cut even when it has many possible residues. -/
private theorem divide (i : ℕ) {lo hi t : ℕ} {S : List ℕ} {steps : List Lift.Step}
    (hx : part lo hi t S (steps.take i) = true)
    (hy : excludes lo hi (advance t S (steps.take i)).1 (advance t S (steps.take i)).2
      (steps.drop i) = true) : excludes lo hi t S steps = true := by
  induction i generalizing t S steps with
  | zero => exact hy
  | succ i ih =>
    cases steps with
    | nil => exact hy
    | cons w rest =>
      rw [List.take_succ_cons, part, Bool.and_eq_true] at hx
      rw [excludes, Bool.and_eq_true]
      exact ⟨hx.1, ih hx.2 hy⟩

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

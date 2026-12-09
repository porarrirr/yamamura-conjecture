import Mathlib

/-!
# Endpoint telescoping for conductor blocks

Candidate, Lean 4.36.0 not run. The arithmetic interpretation and
characteristic-two cyclic nilpotence remain separate obligations.
-/

namespace Yamamura.Research.SquareExponentAggregateCut

open scoped BigOperators

theorem sum_forward_diff {A : Type*} [AddCommGroup A]
    (f : ℕ → A) (m : ℕ) :
    (∑ i ∈ Finset.range m, (f (i + 1) - f i)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    abel

def endpointDiff {G A : Type*} [Monoid G] [AddCommGroup A]
    (a : G) (f : G → A) : G → A :=
  fun x => f (x * a) - f x

theorem sum_endpointDiff {G A : Type*} [Monoid G] [AddCommGroup A]
    (a : G) (f : G → A) (x : G) (m : ℕ) :
    (∑ i ∈ Finset.range m, endpointDiff a f (x * a ^ i)) =
      endpointDiff (a ^ m) f x := by
  simpa [endpointDiff, pow_succ, mul_assoc] using
    (sum_forward_diff (fun i => f (x * a ^ i)) m)

theorem endpointDiff_comm {G A : Type*} [CommMonoid G] [AddCommGroup A]
    (a b : G) (f : G → A) :
    endpointDiff a (endpointDiff b f) = endpointDiff b (endpointDiff a f) := by
  funext x
  have h : (x * a) * b = (x * b) * a := by ac_rfl
  simp only [endpointDiff, h]
  abel

theorem endpointDiff_of_constant {G A : Type*} [Monoid G] [AddCommGroup A]
    (a : G) (c : A) :
    endpointDiff a (fun _ => c) = 0 := by
  funext x
  simp [endpointDiff]

end Yamamura.Research.SquareExponentAggregateCut

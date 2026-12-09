module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.EndpointNilpotenceInput

open Finset

/-- Endpoint difference operator (as in `SquareExponentAggregateCut`). -/
public def endpointDiff {G A : Type*} [Monoid G] [AddCommGroup A]
    (a : G) (f : G → A) : G → A :=
  fun x => f (x * a) - f x

/-- Forward differences telescope over a full period. -/
public theorem sum_forward_diff {A : Type*} [AddCommGroup A]
    (f : ℕ → A) (m : ℕ) :
    (∑ i ∈ Finset.range m, (f (i + 1) - f i)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- Block endpoint telescoping. -/
public theorem sum_endpointDiff {G A : Type*} [Monoid G] [AddCommGroup A]
    (a : G) (f : G → A) (x : G) (m : ℕ) :
    (∑ i ∈ Finset.range m, endpointDiff a f (x * a ^ i)) =
      endpointDiff (a ^ m) f x := by
  simpa [endpointDiff, pow_succ, mul_assoc] using
    (sum_forward_diff (fun i => f (x * a ^ i)) m)

/-- Cyclic nilpotence: when `a` has period dividing `m`, the full-period
endpoint sum vanishes identically. This is the characteristic-two cyclic
nilpotence input for the aggregate block cancellation. -/
public theorem sum_endpointDiff_periodic {G A : Type*} [Monoid G] [AddCommGroup A]
    (a : G) (f : G → A) (x : G) {m : ℕ} (ha : a ^ m = 1) :
    (∑ i ∈ Finset.range m, endpointDiff a f (x * a ^ i)) = 0 := by
  rw [sum_endpointDiff a f x m, ha]
  simp [endpointDiff]

/-- The endpoint difference of a periodic point at its own period vanishes. -/
public theorem endpointDiff_period_eq_zero {G A : Type*} [Monoid G] [AddCommGroup A]
    {a : G} (f : G → A) (x : G) {m : ℕ} (ha : a ^ m = 1) :
    endpointDiff (a ^ m) f x = 0 := by
  rw [ha]
  simp [endpointDiff]

end Yamamura.Research.EndpointNilpotenceInput

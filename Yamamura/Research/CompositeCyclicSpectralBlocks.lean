import Mathlib

namespace Yamamura.Research.CompositeCyclicSpectralBlocks

open scoped BigOperators

/-- Elementary telescoping used to sum character differences over conductor intervals.
    The full cyclic spectral theorem and actual-resultant bridge are separate obligations. -/
theorem sum_forward_sub {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- A shifted interval telescopes to its two endpoints. -/
theorem sum_shifted_forward_sub {A : Type*} [AddCommGroup A]
    (f : ℕ → A) (a n : ℕ) :
    (∑ i ∈ Finset.range n, (f (a + i + 1) - f (a + i))) =
      f (a + n) - f a := by
  simpa only [Nat.add_assoc, Nat.add_zero] using
    (sum_forward_sub (fun i => f (a + i)) n)

/-- Two-dimensional rectangular telescoping. Specialize to ZMod 2 to
    obtain the four-corner sum in the character calculation. -/
theorem sum_rectangle_sub {A : Type*} [AddCommGroup A]
    (f : ℕ → ℕ → A) (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      ((f (i+1) (j+1) - f i (j+1)) - (f (i+1) j - f i j))) =
      (f m n - f 0 n) - (f m 0 - f 0 0) := by
  calc
    _ = ∑ i ∈ Finset.range m,
        ((f (i+1) n - f i n) - (f (i+1) 0 - f i 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact sum_forward_sub (fun j => f (i+1) j - f i j) n
    _ = ∑ i ∈ Finset.range m,
        ((f (i+1) n - f (i+1) 0) - (f i n - f i 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      abel
    _ = _ := by
      rw [sum_forward_sub (fun i => f i n - f i 0) m]
      abel

end Yamamura.Research.CompositeCyclicSpectralBlocks

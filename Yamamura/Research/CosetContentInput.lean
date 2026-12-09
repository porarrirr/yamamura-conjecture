module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CosetContentInput

/-- Common divisors pass to the gcd, the coset-content extraction input. -/
public theorem dvd_gcd_input {k a b : ℕ} (ha : k ∣ a) (hb : k ∣ b) :
    k ∣ Nat.gcd a b :=
  Nat.dvd_gcd ha hb

/-- The gcd divides each argument. -/
public theorem gcd_dvd_input (a b : ℕ) :
    Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b :=
  ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩

/-- Base divisibility raises to powers: `a ∣ b` implies `a^n ∣ b^n`, the
content-power divisibility input `C^h ∣ R^h`. -/
public theorem pow_dvd_pow_of_dvd_input {a b : ℕ} (h : a ∣ b) (n : ℕ) :
    a ^ n ∣ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Nat.mul_dvd_mul ih h

/-- Power divisibility in a commutative monoid, the general form. -/
public theorem pow_dvd_pow_comm {M : Type*} [CommMonoid M] {a b : M} (h : a ∣ b) (n : ℕ) :
    a ^ n ∣ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_dvd_mul ih h

/-- Rotation invariance of periodic range sums: shifting a period-`n` function
by one does not change its full-period sum, the cyclic convolution input. -/
public theorem sum_range_rotate_periodic {M : Type*} [AddCancelCommMonoid M]
    {f : ℕ → M} {n : ℕ} (hf : ∀ x, f (x + n) = f x) :
    ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.range n, f i := by
  have hsucc : ∑ i ∈ Finset.range (n + 1), f i = ∑ i ∈ Finset.range n, f i + f n :=
    Finset.sum_range_succ f n
  have hsucc' : ∑ i ∈ Finset.range (n + 1), f i = f 0 + ∑ i ∈ Finset.range n, f (i + 1) := by
    rw [Finset.sum_range_succ', add_comm]
  have h0 : f 0 = f n := by
    have hfn := hf 0
    simpa using hfn.symm
  have heq : ∑ i ∈ Finset.range n, f i + f n = f 0 + ∑ i ∈ Finset.range n, f (i + 1) :=
    hsucc.symm.trans hsucc'
  rw [h0, add_comm (∑ i ∈ Finset.range n, f i) (f n)] at heq
  exact (add_left_cancel heq).symm

end Yamamura.Research.CosetContentInput

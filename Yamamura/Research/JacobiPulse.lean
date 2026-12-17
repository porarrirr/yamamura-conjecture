module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Field.GeomSum

/-! # The full-period term of the odd Jacobi sign calculation -/

@[expose] public section
namespace Yamamura.Research.JacobiPulse

open Finset

variable {K : Type*} [Field K] {z : K} {r : ℕ}

/-- Bit of the interval sign, repeated with period c. -/
def pulse (K : Type*) [Field K] (c i : ℕ) : K :=
  if c < 4 * (i % c) ∧ 4 * (i % c) < 3 * c then 1 else 0

def coeff (z : K) (r : ℕ) (f : ℕ → K) := ∑ i ∈ range r, z ^ i * f i

private theorem vanish (hz : IsPrimitiveRoot z r) {k : ℕ} (hk : 0 < k) (hlt : k < r)
    (f : ℕ → K) (hr : ∀ i, f (i + r) = f i) (hs : ∀ i, f (i + k) = f i) :
    coeff z r f = 0 := by
  let g := fun i => z ^ i * f i
  have e : (∑ i ∈ range k, g i) + (∑ i ∈ range r, g (k + i)) =
      (∑ i ∈ range r, g i) + (∑ i ∈ range k, g (r + i)) := by
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm k r]
  have eg (i : ℕ) : g (r + i) = g i := by
    simp only [g, Nat.add_comm r i, hr, pow_add, hz.pow_eq_one, mul_one]
  have ek (i : ℕ) : g (k + i) = z ^ k * g i := by
    dsimp [g]
    rw [show f (k+i) = f i by rw [add_comm k, hs], pow_add, mul_assoc]
  simp only [eg, ek, ← mul_sum] at e
  rw [add_comm (∑ i ∈ range k, g i)] at e
  have ee := add_right_cancel e
  change (∑ i ∈ range r, g i) = 0
  exact (mul_eq_zero.mp (show (z ^ k - 1) * (∑ i ∈ range r, g i) = 0 by
    rw [sub_mul, one_mul, ee, sub_self])).resolve_left
      (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hk.ne' hlt))

/-- The primitive Fourier coefficient is nonzero in any field with
a primitive r-th root. In characteristic two this detects sign parity. -/
theorem pulse_coeff (hz : IsPrimitiveRoot z r) (hr : 3 ≤ r) :
    coeff z r (pulse K r) ≠ 0 := by
  let a := r / 4 + 1
  let b := (3*r+3) / 4
  have hab : a < b := by dsimp [a,b]; omega
  have hb : b ≤ r := by dsimp [b]; omega
  have hf : (range r).filter (fun i => r < 4 * (i % r) ∧ 4 * (i % r) < 3 * r) = Ico a b := by
    ext i
    rw [mem_filter, mem_range, mem_Ico]
    by_cases hi : i < r
    · rw [Nat.mod_eq_of_lt hi]
      dsimp [a,b]; omega
    · omega
  have hne : z ≠ 1 := hz.ne_one (by omega)
  unfold coeff pulse
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, hf, geom_sum_Ico hne hab.le]
  apply div_ne_zero _ (sub_ne_zero.mpr hne)
  have ha : 0 < a := Nat.succ_pos _
  intro h
  apply hz.pow_ne_one_of_pos_of_lt (show b - a ≠ 0 by omega) (by omega)
  apply mul_left_cancel₀ (pow_ne_zero a (hz.ne_zero (by omega)))
  rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one]
  exact sub_eq_zero.mp h

/-- Arbitrary functions of shorter periods cannot sum to the interval bit.
Each period divides r, expressed by also requiring r-periodicity. -/
theorem pulse_not_sum (hz : IsPrimitiveRoot z r) (hr : 3 ≤ r)
    {ι : Type*} (S : Finset ι) (f : ι → ℕ → K)
    (h : ∀ c ∈ S, (∀ i, f c (i+r) = f c i) ∧
      ∃ k, 0 < k ∧ k < r ∧ ∀ i, f c (i+k) = f c i) :
    ¬∀ i, pulse K r i = ∑ c ∈ S, f c i := by
  intro e
  apply pulse_coeff hz hr
  unfold coeff
  simp only [e, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro c hc
  obtain ⟨hp,k,hk,hlt,hs⟩ := h c hc
  exact vanish hz hk hlt (f c) hp hs

end Yamamura.Research.JacobiPulse

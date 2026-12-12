module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

/-! Algebraic sublemmas for the wild-layer norm calculation. -/

namespace Yamamura.Research.WildLayerSquareclass
open Finset

/-- Twisted summation by parts, including the end term. -/
public theorem twisted_telescoping {R : Type*} [CommRing R]
    (z : R) (P : ℕ → R) (n : ℕ) :
    z * (∑ j ∈ range n, z ^ j * P (j + 1))
      - (∑ j ∈ range n, z ^ j * P j) = z ^ n * P n - P 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, pow_succ]
    rw [mul_add, add_sub_add_comm, ih]
    ring

/-- The zeroth moment cancels when the geometric ratio has no fixed part. -/
public theorem twisted_zeroth {R : Type*} [CommRing R] [IsDomain R]
    (z : R) (n : ℕ) (hn : z ^ n = 1) (hz : z ≠ 1) :
    (∑ j ∈ range n, z ^ j) = 0 := by
  have h := twisted_telescoping z (fun _ => (1 : R)) n
  simp only [mul_one, hn, sub_self] at h
  apply (mul_eq_zero.mp (show (z - 1) * (∑ j ∈ range n, z ^ j) = 0 by
    rw [sub_mul, one_mul]; exact h)).resolve_left (sub_ne_zero.mpr hz)

/-- The first nonconstant coefficient uses this exact first moment. -/
public theorem twisted_first {R : Type*} [CommRing R] [IsDomain R]
    (z : R) (n : ℕ) (hn : z ^ n = 1) (hz : z ≠ 1) :
    (z - 1) * (∑ j ∈ range n, z ^ j * (j : R)) = (n : R) := by
  have h := twisted_telescoping z (fun j => (j : R)) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hn, one_mul, sub_zero,
    mul_add, mul_one, sum_add_distrib, twisted_zeroth z n hn hz, add_zero] at h
  rwa [sub_mul, one_mul]

/-- In the quotient where the interval length vanishes, every twisted moment vanishes.
The unit assumption is valid in the unramified quotient for a nonidentity tame root. -/
public theorem twisted_all_mod_length {R : Type*} [CommRing R] (z : R) (n j : ℕ)
    (hn : z ^ n = 1) (hN : (n : R) = 0) (hz : IsUnit (z - 1)) :
    (∑ r ∈ range n, z ^ r * (r : R) ^ j) = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let S : ℕ → R := fun i => ∑ r ∈ range n, z ^ r * (r : R) ^ i
    change S j = 0
    have hstep : (∑ r ∈ range n, z ^ r * ((r : R) + 1) ^ j) = S j := by
      simp only [add_pow, one_pow, mul_one, mul_sum]
      rw [sum_comm, sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, mul_one]
      suffices hzero :
          (∑ i ∈ range j, ∑ r ∈ range n, z ^ r * ((r : R) ^ i * ↑(j.choose i))) = 0 by
        rw [hzero, zero_add]
      apply sum_eq_zero
      intro i hi
      simp only [← mul_assoc, ← sum_mul]
      rw [ih i (mem_range.mp hi), zero_mul]
    have ht := twisted_telescoping z (fun r => (r : R) ^ j) n
    simp only [Nat.cast_add, Nat.cast_one, hn, hN, one_mul, Nat.cast_zero, sub_self] at ht
    change z * (∑ r ∈ range n, z ^ r * ((r : R) + 1) ^ j) - S j = 0 at ht
    rw [hstep] at ht
    apply hz.mul_right_inj.mp
    rw [mul_zero, sub_mul, one_mul]
    exact ht

/-- A lower denominator band costs at least two extra powers. -/
public theorem earlier_band_cost (h s k v : ℕ)
    (hks : k ≤ s) (hs : s ≤ h) (hv : v + 1 < k) :
    h + s - 2 * k + 2 + 2 ≤ h - v + (k - v) + (s - k) := by omega

/-- The degree-\(p^{k-1}(p-1)\) norm base is even, leaving the angular order. -/
public theorem angular_norm_parity (p f e w r : ℕ) (hp : Odd p) (he : Odd e) :
    (f * (e * (p - 1) * w + e * r)) % 2 = (f * r) % 2 := by
  have hp' : (p - 1) % 2 = 0 := by
    obtain ⟨k, _hk⟩ := hp
    omega
  have he' : e % 2 = 1 := by
    obtain ⟨k, hk⟩ := he
    omega
  simp [Nat.mul_mod, Nat.add_mod, hp', he']

/-- Transfer of the hyperbolic part from the first layer removes an even number of planes. -/
public theorem transferred_planes_even (a b f : ℕ) (ha : Even a) (hb : Even b) :
    Even (f * a * b / 2) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨f * i * j, ?_⟩
  rw [hi, hj]
  have he : f * (i + i) * (j + j) = (f * i * j + f * i * j) * 2 := by ring
  rw [he]
  omega

end Yamamura.Research.WildLayerSquareclass

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-! Algebra for the two-layer cyclic character test. -/

public section

namespace Yamamura.Research.CriticalConjugate

open Finset

/-- Inverting a circulant by a Bezout identity works even for a quotient
with zero divisors. -/
theorem cyclic_zero {R : Type*} [CommRing R] (u v x : R)
    (hinv : v * u = 1) (h : u * x = 0) : x = 0 := by
  calc
    x = v * u * x := by rw [hinv, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

/-- Two character rows separate both whole families of conjugates. -/
theorem two_rows {R : Type*} [CommRing R] (a b c d v x y : R)
    (hinv : v * (a * d - b * c) = 1)
    (h : a * x + b * y = 0) (k : c * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply cyclic_zero _ _ _ hinv
    calc
      _ = d * (a * x + b * y) - b * (c * x + d * y) := by ring
      _ = 0 := by rw [h, k]; ring
  · apply cyclic_zero _ _ _ hinv
    calc
      _ = a * (c * x + d * y) - c * (a * x + b * y) := by ring
      _ = 0 := by rw [h, k]; ring

/-- After all retained valuations vanish, the unit equations remove the
erased place. Descent then kills the two evaluation rows. -/
theorem erase_and_separate {R : Type*} [CommRing R]
    (a b c d v u w e x y : R)
    (hdet : v * (a * d - b * c) = 1) (hu : w * u = 1)
    (hrec : u * e = 0)
    (hdesc : e = 0 → a * x + b * y = 0 ∧ c * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨h, k⟩ := hdesc (cyclic_zero _ _ _ hu hrec)
  exact two_rows a b c d v x y hdet h k

/-- A cyclic row fixed by a subgroup of order a prime divisor is
annihilated by the corresponding factor of the difference product. -/
theorem invariant_zero {R : Type*} [CommRing R] (x h rest : R)
    (hf : h * x = x) : (1 - h) * rest * x = 0 := by
  rw [mul_right_comm, sub_mul, one_mul, hf, sub_self, zero_mul]

/-- If the linear combinations detected by a nonzero difference operator
separate two columns, one surviving row cannot suffice. -/
theorem two_survivors {R ι : Type*} [CommRing R] (a b : ι → R) (t : R)
    (ht : t ≠ 0)
    (h : ∀ x y : R, (∀ i, t * a i * x + t * b i * y = 0) →
      t * x = 0 ∧ t * y = 0) :
    ∃ i j : ι, i ≠ j ∧ (t * a i ≠ 0 ∨ t * b i ≠ 0) ∧
      (t * a j ≠ 0 ∨ t * b j ≠ 0) := by
  classical
  have hi : ∃ i, t * a i ≠ 0 := by
    by_contra! hz
    have he := (h 1 0 (fun i => by rw [hz i]; ring)).1
    exact ht (by simpa using he)
  obtain ⟨i, hi⟩ := hi
  by_contra! hn
  apply hi
  apply (h (-b i) (a i) _).2
  intro j
  by_cases he : i = j
  · subst j; ring
  · obtain ⟨ha, hb⟩ := hn i j he (Or.inl hi)
    rw [ha, hb]; ring

/-- The dyadic first corrections cancel at a pair of inverse roots. -/
theorem dyadic_pair {R : Type*} [CommRing R] (a b c : R) :
    (1 + 2*a + 4*b) * (1 - 2*a + 4*c) =
      1 + 4*(b + c - a^2 + 2*a*(c-b) + 4*b*c) := by
  ring

end Yamamura.Research.CriticalConjugate

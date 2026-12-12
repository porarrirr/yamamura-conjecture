module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.TwoTowerSquareclassRank

/-- Inversion flips each tower character: the two multiplier ratios
are minus inverse and minus the element, respectively. -/
theorem invert_tower_ratios {F : Type*} [Field F] {a x y : F}
    (ha : a ≠ 1) (hx : x ≠ 0) (hx1 : x ≠ 1) :
    (x⁻¹ - 1) / (a - 1) = (-x⁻¹) * ((x - 1) / (a - 1)) ∧
    (y - 1) / (x⁻¹ - 1) = (-x) * ((y - 1) / (x - 1)) := by
  constructor
  · field_simp [hx, sub_ne_zero.mpr ha]
    ring
  · have haux : x⁻¹ - 1 = -(x - 1) / x := by
      field_simp [hx]
      ring
    rw [haux, div_div_eq_mul_div]
    field_simp [sub_ne_zero.mpr hx1]

open Polynomial in
/-- Exact scalar evaluation on each prime-power layer. -/
theorem cyclotomic_layer_eval {F : Type*} [Field F] {q : ℕ}
    (hq : q.Prime) (z : F) (j : ℕ) (h : z ^ (q ^ j) ≠ 1) :
    (cyclotomic (q ^ (j + 1)) F).eval z =
      (z ^ (q ^ (j + 1)) - 1) / (z ^ (q ^ j) - 1) := by
  rw [cyclotomic_prime_pow_eq_geom_sum hq]
  change evalRingHom z (∑ i ∈ Finset.range q, (X ^ (q ^ j)) ^ i) = _
  rw [map_sum]
  change (∑ i ∈ Finset.range q, eval z ((X ^ (q ^ j)) ^ i)) = _
  simp only [eval_pow, eval_X]
  apply (eq_div_iff (sub_ne_zero.mpr h)).2
  rw [geom_sum_mul, ← pow_mul, ← pow_succ]

private theorem same_parity {a b c d : Bool} (h : Bool.xor a b = Bool.xor c d) :
    (a = c ∧ b = d) ∨ ((!a) = c ∧ (!b) = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- One symmetry flips both signs and another flips only their product at
sign level. This already ensures all four joint signatures exist. -/
theorem four_signatures {S : Type*} [Nonempty S] (a b : S → Bool) (neg twist : S → S)
    (hn : ∀ x, a (neg x) = !(a x) ∧ b (neg x) = !(b x))
    (ht : ∀ x, Bool.xor (a (twist x)) (b (twist x)) = !(Bool.xor (a x) (b x)))
    (i j : Bool) : ∃ x, a x = i ∧ b x = j := by
  obtain ⟨x⟩ := ‹Nonempty S›
  have hh : ∃ y, Bool.xor (a y) (b y) = Bool.xor i j := by
    by_cases h : Bool.xor (a x) (b x) = Bool.xor i j
    · exact ⟨x,h⟩
    · refine ⟨twist x, ?_⟩
      rw [ht]
      cases h₁ : Bool.xor (a x) (b x) <;> cases h₂ : Bool.xor i j <;> simp_all
  obtain ⟨y,hy⟩ := hh
  rcases same_parity hy with h | h
  · exact ⟨y,h⟩
  · exact ⟨neg y,(hn y).1.trans h.1,(hn y).2.trans h.2⟩

/-- Varying the two signatures while the base signature is held fixed
rules out any relation with a nonzero tower coefficient. -/
theorem independent_modulo_fixed_base_signature {S : Type*} (base a b : S → Bool)
    (c : Bool) (h : ∀ u v, ∃ x, base x = c ∧ a x = u ∧ b x = v)
    (s₀ s₁ s₂ : Bool)
    (hc : ∀ x, Bool.xor (s₀ && base x) (Bool.xor (s₁ && a x) (s₂ && b x)) = false) :
    s₁ = false ∧ s₂ = false := by
  obtain ⟨x,hx₀,hx₁,hx₂⟩ := h false false
  obtain ⟨y,hy₀,hy₁,hy₂⟩ := h true false
  obtain ⟨z,hz₀,hz₁,hz₂⟩ := h false true
  have h0 := hc x
  have h1 := hc y
  have h2 := hc z
  simp only [hx₀,hx₁,hx₂,hy₀,hy₁,hy₂,hz₀,hz₁,hz₂] at h0 h1 h2
  cases s₀ <;> cases c <;> cases s₁ <;> cases s₂ <;> simp_all

/-- Nonzero distinct parity columns have two distinct support rows with
nonzero determinant. At least one row is odd for the product. -/
theorem independent_support_rows {S : Type*} (a b : S → Bool)
    (ha : ∃ i, a i = true) (hb : ∃ i, b i = true) (hd : ∃ i, a i ≠ b i) :
    ∃ i j, i ≠ j ∧ Bool.xor (a i && b j) (a j && b i) = true ∧
      (Bool.xor (a i) (b i) = true ∨ Bool.xor (a j) (b j) = true) := by
  obtain ⟨i,hi⟩ := ha
  cases hbi : b i with
  | false =>
    obtain ⟨j,hj⟩ := hb
    have hne : i ≠ j := by intro h; subst j; simp_all
    exact ⟨i,j,hne,by simp [hi,hj,hbi],Or.inl (by simp [hi,hbi])⟩
  | true =>
    obtain ⟨j,hj⟩ := hd
    have hne : i ≠ j := by intro h; subst j; simp_all
    refine ⟨i,j,hne,?_,Or.inr ?_⟩ <;>
      cases ha' : a j <;> cases hb' : b j <;> simp_all

theorem anchor_phase :
    4 * 59^4 < (3 * 2^24 : ℕ) ∧ 7 * 2^24 < (12 * 59^4 : ℕ) ∧
    4 * 227^3 < (3 * 2^24 : ℕ) ∧ 7 * 2^24 < (12 * 227^3 : ℕ) := by decide

theorem anchor_cutoff :
    (9 * 1709^2 : ℕ) = 26286129 ∧
    5127^2 ≤ (26286129 : ℕ) ∧ 26286129 < (5128^2 : ℕ) ∧
    2 * 8762051 ≤ (26286129 : ℕ) ∧ 26286129 < (3 * 8762051 : ℕ) := by decide

end Yamamura.TwoTowerSquareclassRank

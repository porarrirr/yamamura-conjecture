module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp

public section

namespace Yamamura.Research.ReciprocalGapOrder

/-- The two roots of a nonzero multiplicative trace fibre are reciprocal. -/
theorem trace_eq_iff {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    x + x⁻¹ = y + y⁻¹ ↔ x = y ∨ x * y = 1 := by
  constructor
  · intro h
    have hp : (x - y) * (x * y - 1) = 0 := by
      calc
        (x - y) * (x * y - 1) = (x + x⁻¹ - (y + y⁻¹)) * (x * y) := by
          field_simp;
          ring
        _ = 0 := by rw [h, sub_self, zero_mul]
    rcases mul_eq_zero.mp hp with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · exact Or.inr (sub_eq_zero.mp h')
  · rintro (h | h)
    · rw [h]
    · have hh : y = x⁻¹ := eq_inv_of_mul_eq_one_right h
      rw [hh, inv_inv, add_comm x]

/-- Frobenius acts as the short gap on every n-torsion element. -/
theorem pow_gap {M : Type*} [Monoid M] (x : M) (n g m : ℕ) (hx : x ^ n = 1) :
    x ^ ((n + g)^m) = x ^ (g^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (n + g), pow_succ g, pow_mul, pow_mul, ih, pow_add]
    rw [← pow_mul, Nat.mul_comm (g^m) n, pow_mul, hx, one_pow, one_mul]

/-- A trace fixed by the m-th Frobenius gives a signed order divisor. -/
theorem order_dvd_gap {K : Type*} [Field K] (x : K) (n g m : ℕ)
    (hx : x ≠ 0) (hn : x^n = 1) (hg : 0 < g)
    (h : x^((n+g)^m) + (x^((n+g)^m))⁻¹ = x + x⁻¹) :
    orderOf x ∣ g^m - 1 ∨ orderOf x ∣ g^m + 1 := by
  rw [pow_gap x n g m hn] at h
  rcases (trace_eq_iff _ _ (pow_ne_zero _ hx) hx).mp h with h' | h'
  · left
    apply orderOf_dvd_of_pow_eq_one
    have he : g^m - 1 + 1 = g^m := by
      have hh : 0 < g^m := Nat.pow_pos hg
      omega
    have hc : x^(g^m-1) * x = 1 * x := by
      rw [one_mul, ← pow_succ, he, h']
    exact mul_right_cancel₀ hx hc
  · right
    exact orderOf_dvd_of_pow_eq_one (by simpa only [pow_succ] using h')

/-- For a safe prime q=2r+1, a non-sign class has no trace return before r. -/
theorem safe_order_floor (r f m : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hf : f ∣ 2*r)
    (hf1 : f ≠ 1) (hf2 : f ≠ 2) (hm : f ∣ 2*m) (hm0 : 0 < m) :
    r ≤ m := by
  have hpr : r ∣ f ∨ r ∣ (2*r)/f := by
    have e : f * ((2*r)/f) = 2*r := Nat.mul_div_cancel' hf
    exact hr.dvd_mul.mp (e.symm ▸ dvd_mul_left r 2)
  have hf' : r ∣ f := by
    rcases hpr with h | h
    · exact h
    · obtain ⟨k,hk⟩ := h
      have he : f * (r*k) = 2*r := hk ▸ Nat.mul_div_cancel' hf
      have he' : r*(f*k) = r*2 := by
        calc
          r*(f*k) = f*(r*k) := by ac_rfl
          _ = 2*r := he
          _ = r*2 := Nat.mul_comm _ _
      have hfk : f*k = 2 := Nat.eq_of_mul_eq_mul_left hr.pos he'
      have hd : f ∣ 2 := ⟨k,hfk.symm⟩
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd with h1 | h2
      · exact (hf1 h1).elim
      · exact (hf2 h2).elim
  have H : r ∣ 2*m := dvd_trans hf' hm
  rcases hr.dvd_mul.mp H with h | h
  · have he := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h
    rcases he with h1 | h2
    · exact (hr.ne_one h1).elim
    · exact (hr2 h2).elim
  · exact Nat.le_of_dvd hm0 h

/-- Distinct Frobenius translates of a trace root consume the trace degree. -/
theorem trace_degree_budget {K : Type*} [Field K] (E : Polynomial K)
    (hE : E ≠ 0) (a : ℕ → K) (m : ℕ)
    (ha : ∀ i < m, E.eval (a i) = 0)
    (hi : Set.InjOn a (Set.Iio m)) : m ≤ E.natDegree := by
  classical
  have hI : Set.InjOn a ↑(Finset.range m) := by simpa using hi
  have hsub : (Finset.range m).image a ⊆ E.roots.toFinset := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE).mpr (ha j (Finset.mem_range.mp hj)))
  calc
    m = ((Finset.range m).image a).card := by rw [Finset.card_image_of_injOn hI, Finset.card_range]
    _ ≤ E.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ E.roots.card := Multiset.toFinset_card_le _
    _ ≤ E.natDegree := E.card_roots'

/-- The signed divisor condition implies the effective logarithmic gap bound. -/
theorem signed_divisor_bound (d g m h : ℕ) (hg : 2 ≤ g) (hm : 0 < m) (hh : m ≤ h)
    (hd : d ∣ g^m - 1 ∨ d ∣ g^m + 1) : d ≤ g^h + 1 := by
  have hbase : 0 < g^m - 1 := by
    have h2 : 2 ≤ 2^m := by
      have H := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ m by omega)
      simpa using H
    have h3 : 2^m ≤ g^m := Nat.pow_le_pow_left hg m
    omega
  have hpow : g^m ≤ g^h := Nat.pow_le_pow_right (by omega) hh
  rcases hd with ha | ha
  · have H := Nat.le_of_dvd hbase ha
    omega
  · have H := Nat.le_of_dvd (Nat.succ_pos _) ha
    omega

end Yamamura.Research.ReciprocalGapOrder

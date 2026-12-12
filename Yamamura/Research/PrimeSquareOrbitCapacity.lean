module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Polynomial

namespace Yamamura.Research.PrimeSquareOrbitCapacity

/-- One coefficient of the derivative of the reciprocal sum. -/
theorem reciprocal_weight {K : Type*} [Field K] (a c : K)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    a * (a⁻¹ + c⁻¹) = (a+c)*c⁻¹ := by
  field_simp; ring

/-- A zero and a derivative zero at each point use two independent
slots in the polynomial root multiset. A disjoint known root uses one more. -/
theorem double_capacity {K : Type*} [Field K] [DecidableEq K]
    (W : K[X]) (hW : W ≠ 0) (s : Finset K) (a : K)
    (ha : a ∉ s) (hzero : W.IsRoot a)
    (hs : ∀ x ∈ s, W.IsRoot x ∧ W.derivative.IsRoot x) :
    2*s.card+1 ≤ W.natDegree := by
  have hsub : s.val + s.val + ({a} : Multiset K) ≤ W.roots := by
    refine Multiset.le_iff_count.mpr fun x => ?_
    rw [Multiset.count_add, Multiset.count_add, Polynomial.count_roots]
    by_cases hx : x ∈ s
    · have hxa : x ≠ a := fun he => ha (he ▸ hx)
      have htwo := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hW).mpr (hs x hx)
      have hcount : s.val.count x = 1 := Multiset.count_eq_one_of_mem s.nodup hx
      simp [hcount, hxa]
      omega
    · by_cases hxa : x = a
      · subst x
        have hpos : 0 < W.rootMultiplicity a := by
          rw [← Polynomial.count_roots]
          exact Multiset.count_pos.mpr ((Polynomial.mem_roots hW).mpr hzero)
        have hcount : s.val.count a = 0 := Multiset.count_eq_zero_of_notMem ha
        have hle : 1 ≤ W.rootMultiplicity a := hpos
        simpa [hcount] using hle
      · have hcount : s.val.count x = 0 := Multiset.count_eq_zero_of_notMem hx
        simp [hcount, hxa]
  have hc := Multiset.card_le_card hsub
  simp only [Multiset.card_add, Finset.card_val, Multiset.card_singleton] at hc
  have hb := Polynomial.card_roots' W
  omega

/-- If the reciprocal sum differentiates to a scalar times the
reflected polynomial, every simultaneous root costs two slots. -/
theorem reflected_band_capacity {K : Type*} [Field K] [DecidableEq K]
    (H R : K[X]) (c : K) (s : Finset K) (b : ℕ)
    (hW : X*(H+R) ≠ 0) (hh : (X*(H+R)).derivative = C c * R)
    (hdeg : (X*(H+R)).natDegree ≤ b) (h0 : (0 : K) ∉ s)
    (hs : ∀ x ∈ s, H.IsRoot x ∧ R.IsRoot x) :
    2*s.card+1 ≤ b := by
  apply le_trans ?_ hdeg
  apply double_capacity _ hW s 0 h0
  · simp [Polynomial.IsRoot]
  · intro x hx
    have h := hs x hx
    have hH : H.eval x = 0 := h.1
    have hR : R.eval x = 0 := h.2
    simp [Polynomial.IsRoot, hh, hH, hR]

/-- A reciprocal pair of odd-degree inverse orbits has at least 2f roots. -/
theorem two_orbits_require (b f d : ℕ) (hd : 2*f ≤ d)
    (capacity : 2*d+1 ≤ b) : 4*f+1 ≤ b := by omega

/-- The maximal-band power-gap calculation leaves exactly one quotient. -/
theorem unique_open_quotient (p n k : ℕ) (hn : 0 < n)
    (lo : p*n < k*n) (hi : k*n < (p+2)*n) : k=p+1 := by
  have lo' := (Nat.mul_lt_mul_right hn).mp lo
  have hi' := (Nat.mul_lt_mul_right hn).mp hi
  omega

end Yamamura.Research.PrimeSquareOrbitCapacity

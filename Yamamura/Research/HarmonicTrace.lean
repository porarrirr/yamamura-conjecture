module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Residue identities for the harmonic trace transfer. -/

public section

namespace Yamamura.Research.HarmonicTrace

open Finset Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Identify the critical polynomial for the fixed endpoint. -/
theorem harmonic_derivative (n : ℕ) :
    (truncatedLog n).derivative = ∑ i ∈ range n, (X : ℚ[X]) ^ i := by
  rw [truncatedLog, derivative_add, derivative_one, zero_add, derivative_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : (i : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [derivative_C_mul, derivative_X_pow_succ, ← mul_assoc, ← map_mul,
    Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hi, map_one, one_mul]

/-- The residue at infinity vanishes below the penultimate degree. -/
theorem residue_sum {s : Finset K} {P H : K[X]} {c : K}
    (hs : P = C c * Lagrange.nodal s id)
    (hdeg : H.degree < ↑(s.card - 1)) :
    ∑ x ∈ s, H.eval x / P.derivative.eval x = 0 := by
  have he := Lagrange.coeff_eq_sum (s := s) (v := id) (P := H)
    (Set.injOn_id _) (hdeg.trans_le (WithBot.coe_le_coe.mpr (Nat.sub_le _ _)))
  rw [coeff_eq_zero_of_degree_lt hdeg] at he
  rw [hs, derivative_C_mul]
  calc
    _ = (∑ x ∈ s, H.eval (id x) / ∏ y ∈ s.erase x, (id x - id y)) / c := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine sum_congr rfl fun x hx => ?_
      have hd := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hx
      simp only [id_eq] at hd ⊢
      rw [eval_mul, eval_C, hd, Lagrange.eval_nodal, ← div_eq_mul_inv, div_div, mul_comm]
      rfl
    _ = 0 := by rw [← he, zero_div]

/-- The derivative relation transfers the root trace to the critical roots.
Use H = R² or H = (1-X)R² for the two forms. -/
theorem trace_transfer {s t : Finset K} {F G H : K[X]} {c : K}
    (hst : Disjoint s t)
    (hroots : F * G = C c * Lagrange.nodal (s ∪ t) id)
    (hs : ∀ x ∈ s, F.eval x = 0) (ht : ∀ x ∈ t, G.eval x = 0)
    (hder : F.derivative = G)
    (hdeg : H.degree < ↑((s ∪ t).card - 1)) :
    (∑ x ∈ s, H.eval x / G.eval x ^ 2) =
      -(∑ z ∈ t, H.eval z / (F.eval z * G.derivative.eval z)) := by
  have h := residue_sum hroots hdeg
  rw [sum_union hst, derivative_mul, hder] at h
  apply eq_neg_of_add_eq_zero_left
  refine Eq.trans ?_ h
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [eval_add, eval_mul, eval_mul, hs x hx, zero_mul, add_zero, sq]
  · refine sum_congr rfl fun z hz => ?_
    rw [eval_add, eval_mul, eval_mul, ht z hz, zero_mul, zero_add]

/-- In the splitting field only the two root sets and the degree bound
remain as inputs. The derivative equality follows from the endpoint. -/
theorem harmonic_transfer (n : ℕ) (ι : ℚ →+* K) {s t : Finset K} {H : K[X]} {c : K}
    (hst : Disjoint s t)
    (hroots : (truncatedLog n).map ι * (∑ i ∈ range n, X ^ i) =
      C c * Lagrange.nodal (s ∪ t) id)
    (hs : ∀ x ∈ s, ((truncatedLog n).map ι).eval x = 0)
    (ht : ∀ x ∈ t, (∑ i ∈ range n, (X : K[X]) ^ i).eval x = 0)
    (hdeg : H.degree < ↑((s ∪ t).card - 1)) :
    (∑ x ∈ s, H.eval x / (∑ i ∈ range n, (X : K[X]) ^ i).eval x ^ 2) =
      -(∑ z ∈ t, H.eval z / (((truncatedLog n).map ι).eval z *
        (∑ i ∈ range n, (X : K[X]) ^ i).derivative.eval z)) := by
  refine trace_transfer hst hroots hs ht ?_ hdeg
  rw [derivative_map, harmonic_derivative]
  simp only [Polynomial.map_sum, Polynomial.map_pow, map_X]

omit [DecidableEq K] in
/-- With G'(z) z (z-1) = n, the critical coefficient is a square
multiple of (1-z)F(z) when n and z are squares. -/
theorem critical_weight {a g z n : K} (ha : a ≠ 0) (hn : n ≠ 0)
    (hg : g * z * (z - 1) = n) :
    -(1 / (a * g)) = (1 - z) * a * (z / n) * (a⁻¹)^2 := by
  have hgn : g ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hg
    exact hn hg.symm
  field_simp
  rw [← hg]
  ring

end Yamamura.Research.HarmonicTrace

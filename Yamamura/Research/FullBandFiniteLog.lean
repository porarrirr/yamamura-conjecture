module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The generic inversion identity for the finite logarithm in characteristic p.
The individual cyclotomic norm application is a separate arithmetic argument. -/

public section
namespace Yamamura.Research.FullBandFiniteLog

noncomputable def finiteLog (p : ℕ) [Fact p.Prime] (x : ZMod p) : ZMod p :=
  ∑ i ∈ Finset.Icc 1 (p-1), x^i / (i : ZMod p)

theorem finiteLog_inversion {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {x : ZMod p} (hx : x ≠ 0) :
    x^p * finiteLog p x⁻¹ = -finiteLog p x := by
  unfold finiteLog
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun i _ ↦ p-i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi j hj h
    simp only [Finset.mem_Icc] at hi hj
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨p-j,Finset.mem_Icc.mpr (by omega),by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    have hle : i ≤ p := by omega
    have hc : ((p-i : ℕ) : ZMod p) = -(i : ZMod p) := by
      rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    rw [hc, div_neg, inv_pow, ← mul_div_assoc]
    have hprod : x ^ p * (x ^ i)⁻¹ = x ^ (p-i) := by
      rw [← pow_sub₀ x hx hle]
    rw [hprod,neg_neg]

/-- After dividing by the p-th power of 1 minus the argument,
the finite logarithm is invariant under inversion. -/
theorem centered_inversion {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {x : ZMod p} (hx : x ≠ 0) :
    finiteLog p x⁻¹ / (1-x⁻¹)^p = finiteLog p x / (1-x)^p := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hbase : 1-x⁻¹ = -(1-x)/x := by
    field_simp
    ring
  rw [hbase,div_pow,hodd.neg_pow,div_div_eq_mul_div,div_neg,mul_comm (finiteLog p x⁻¹),
    finiteLog_inversion hp2 hx,neg_div,neg_neg]

end Yamamura.Research.FullBandFiniteLog

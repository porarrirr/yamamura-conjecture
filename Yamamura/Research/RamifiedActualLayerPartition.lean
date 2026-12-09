module

public import Yamamura.Target
public import Yamamura.Research.RamifiedLayerIndex
public import Mathlib.Algebra.Polynomial.Eval.Defs
import all Yamamura.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public noncomputable section

open Finset Polynomial

namespace Yamamura.Research.RamifiedActualLayerPartition

variable {R : Type*} [AddCommMonoid R]

/-- Every multiple of p in [0,pM] has exactly one quotient in [0,M]. -/
theorem sum_multiples {p : ℕ} (hp : 0 < p) (M : ℕ) (f : ℕ → R) :
    (∑ j ∈ (range (p*M+1)).filter (fun j => p ∣ j), f j) =
      ∑ k ∈ range (M+1), f (p*k) := by
  refine sum_bij (fun j _ => j/p) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    have he := Nat.mul_div_cancel' hd
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [he]
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  · intro j hj k hk he
    calc
      j = p*(j/p) := (Nat.mul_div_cancel' (mem_filter.mp hj).2).symm
      _ = p*(k/p) := by rw [he]
      _ = k := Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro k hk
    refine ⟨p*k,mem_filter.mpr ⟨mem_range.mpr ?_,dvd_mul_right _ _⟩,?_⟩
    · exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hk)))
    · exact Nat.mul_div_cancel_left _ hp
  · intro j hj
    rw [Nat.mul_div_cancel' (mem_filter.mp hj).2]

variable {E : Type*} [Field E] [CharZero E]

/-- Actual critical value difference, with a zero summand at j=0. -/
def criticalDiff (N : ℕ) (w t : E) : E :=
  ∑ j ∈ range (N+1), ((w*t)^j - w^j)/(j : E)

/-- The part of the critical value difference indexed by units at p. -/
@[expose] def unitDiff (p N : ℕ) (w t : E) : E :=
  ∑ j ∈ (range (N+1)).filter (fun j => ¬ p ∣ j), ((w*t)^j - w^j)/(j : E)

theorem criticalDiff_mul (p M : ℕ) (hp : 0 < p) (w t : E) :
    criticalDiff (p*M) w t =
      unitDiff p (p*M) w t + (p : E)⁻¹*criticalDiff M (w^p) (t^p) := by
  rw [criticalDiff,unitDiff,criticalDiff, mul_sum]
  rw [← sum_filter_add_sum_filter_not (range (p*M+1)) (fun j => p ∣ j),add_comm]
  congr 1
  rw [sum_multiples hp M]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_mul, ← mul_pow]
  simp only [← pow_mul, div_eq_mul_inv, mul_inv_rev]
  ring

omit [CharZero E] in
private theorem criticalDiff_one_t (N : ℕ) (w : E) : criticalDiff N w 1 = 0 := by
  simp [criticalDiff]

/-- Exhaustive p-power partition of the actual scaled value difference.
It requires only t^(p^h)=1, not primitivity; all omitted terms vanish. -/
theorem scaled_criticalDiff_layers (p n e d h : ℕ) (hp : 0 < p)
    (w t : E) (ht : t^(p^h) = 1) :
    (p : E)^(e+d+h)*criticalDiff (n*p^(d+h)) w t =
      ∑ a ∈ range h, (p : E)^(e+d+h-a) *
        unitDiff p (n*p^(d+h-a)) (w^(p^a)) (t^(p^a)) := by
  induction h generalizing w t with
  | zero =>
    have h1 : t = 1 := by simpa using ht
    simp [h1,criticalDiff_one_t]
  | succ h ih =>
    have h1 : (t^p)^(p^h) = 1 := by
      rw [← pow_mul, ← pow_succ' p h]
      exact ht
    have hnz : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdegree : n*p^(d+(h+1)) = p*(n*p^(d+h)) := by
      rw [← Nat.add_assoc,pow_succ]
      ring
    have hscale : (p : E)^(e+d+(h+1))*(p : E)⁻¹ = (p : E)^(e+d+h) := by
      rw [← Nat.add_assoc,pow_succ,mul_assoc,mul_inv_cancel₀ hnz,mul_one]
    have hex (z : E) : (p : E)^(e+d+(h+1))*((p : E)⁻¹*z) = (p : E)^(e+d+h)*z := by
      rw [← mul_assoc,hscale]
    rw [hdegree, criticalDiff_mul p (n*p^(d+h)) hp, mul_add, hex,
      ih (w^p) (t^p) h1, sum_range_succ', Nat.sub_zero, pow_zero, pow_one]
    rw [← hdegree, add_comm]
    simp only [Nat.sub_zero,pow_one]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have hea : e+d+h-a = e+d+(h+1)-(a+1) := by omega
    have hda : d+h-a = d+(h+1)-(a+1) := by omega
    rw [hea,hda,← pow_mul,← pow_mul,pow_succ' p a]

/-- The rational polynomial in the fixed target supplies exactly the
critical difference used above after mapping to any characteristic-zero field. -/
theorem target_eval_difference (N : ℕ) (w t : E) :
    ((Yamamura.truncatedLog N).map (Rat.castHom E)).eval (w*t) -
      ((Yamamura.truncatedLog N).map (Rat.castHom E)).eval w =
      criticalDiff N w t := by
  unfold Yamamura.truncatedLog criticalDiff
  rw [sum_range_succ']
  simp only [pow_zero,sub_self,zero_div,add_zero,Polynomial.map_add,Polynomial.map_one,
    Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,eval_add,eval_one,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X, map_div₀,map_one,map_natCast]
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  ring

end Yamamura.Research.RamifiedActualLayerPartition

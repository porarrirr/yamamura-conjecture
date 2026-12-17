module

public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A common return to an open dyadic interval by integer scaling -/

@[expose] public section
namespace Yamamura.Research.DyadicReturn

private lemma close {x C : ℕ} (hx : 0 < x) (hC : 0 < C) (T : ℕ) :
    ∃ v t c : ℕ, T < v ∧ C ≤ c ∧ c*2^t < (c+1)*x^v ∧ c*x^v < (c+1)*2^t := by
  let D (i : ℕ) := 2^Nat.log 2 (x^i)
  have hp (i : ℕ) : 0 < D i := by unfold D; positivity
  have h₀ (i : ℕ) : D i ≤ x^i := Nat.pow_log_le_self 2 (pow_pos hx i).ne'
  have h₁ (i : ℕ) : C*x^i/D i < 2*C := by
    rw [Nat.div_lt_iff_lt_mul (hp i),mul_comm 2 C,mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ hC
    simpa only [pow_succ,mul_comm 2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x^i)
  let g (i : ℕ) : Fin (2*C) := ⟨_,h₁ i⟩
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber g
  have hh := Set.infinite_coe_iff.mp hc
  obtain ⟨i,hi⟩ := hh.nonempty
  obtain ⟨j,hj,ht⟩ := hh.exists_gt (T+i)
  have he (a : ℕ) (ha : a ∈ g ⁻¹' {c}) : C*x^a/D a = c.val :=
    congrArg Fin.val (show g a = c from ha)
  have hl (a : ℕ) (ha : a ∈ g ⁻¹' {c}) : c.val*D a ≤ C*x^a := by
    rw [←he a ha]; exact Nat.div_mul_le_self _ _
  have hu (a : ℕ) (ha : a ∈ g ⁻¹' {c}) : C*x^a < (c.val+1)*D a := by
    rw [←Nat.div_lt_iff_lt_mul (hp a),he a ha]; omega
  let v := j-i
  let t := Nat.log 2 (x^j) - Nat.log 2 (x^i)
  have hx' : x^j = x^i*x^v := by rw [←pow_add,Nat.add_sub_of_le (by omega : i ≤ j)]
  have hD' : D j = D i * 2^t := by
    have hlog := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_right hx (by omega : i ≤ j))
    unfold D t; rw [←pow_add,Nat.add_sub_of_le hlog]
  refine ⟨v,t,c,by unfold v; omega,?_,?_,?_⟩
  · rw [←he i hi,Nat.le_div_iff_mul_le (hp i)]
    exact Nat.mul_le_mul_left _ (h₀ i)
  · apply Nat.lt_of_mul_lt_mul_left (a := D i)
    calc
      _ = c.val*D j := by rw [hD']; ring
      _ ≤ C*x^j := hl j hj
      _ = C*x^i*x^v := by rw [hx',mul_assoc]
      _ < (c.val+1)*D i*x^v := Nat.mul_lt_mul_of_pos_right (hu i hi) (pow_pos hx _)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := D i)
  calc
    _ = c.val*D i*x^v := by ring
    _ ≤ C*x^i*x^v := Nat.mul_le_mul_right _ (hl i hi)
    _ = C*x^j := by rw [hx',mul_assoc]
    _ < (c.val+1)*D j := hu j hj
    _ = _ := by rw [hD']; ring

/-- The same return time works for every integer strictly inside the interval. -/
theorem common {x a b : ℕ} (hx : 0 < x) (hb : 0 < b) (T : ℕ) :
    ∃ v t : ℕ, T < v ∧ ∀ n : ℕ, a < n → n < b → a*2^t < n*x^v ∧ n*x^v < b*2^t := by
  obtain ⟨v,t,c,hv,hc,h₁,h₂⟩ := close hx hb T
  refine ⟨v,t,hv,fun n hl hu ↦ ?_⟩
  have hn : a*(c+1) ≤ c*n := by nlinarith
  have hm : n*(c+1) ≤ c*b := by nlinarith
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := c+1)
    calc
      _ = a*(c+1)*2^t := by ring
      _ ≤ c*n*2^t := Nat.mul_le_mul_right _ hn
      _ = n*(c*2^t) := by ring
      _ < n*((c+1)*x^v) := Nat.mul_lt_mul_of_pos_left h₁ (by omega)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := c)
  calc
    _ = n*(c*x^v) := by ring
    _ < n*((c+1)*2^t) := Nat.mul_lt_mul_of_pos_left h₂ (by omega)
    _ = n*(c+1)*2^t := by ring
    _ ≤ c*b*2^t := Nat.mul_le_mul_right _ hm
    _ = _ := by ring

end Yamamura.Research.DyadicReturn

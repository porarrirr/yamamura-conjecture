module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-! The abelian-group descent for the two critical divisor classes.
No finiteness or finite generation of the ambient group is used. -/

@[expose] public section
namespace Yamamura.Research.CriticalDescent

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]
  (δ : G →+ V) {D E : G}

/-- A finite-order element of the kernel with no nonzero kernel
two-torsion is a double. Hence a non-double in the kernel has infinite order. -/
theorem not_torsion
    (hinj : ∀ T : G, T + T = 0 → δ T = 0 → T = 0)
    (hD : δ D = 0) (hnd : ¬ ∃ X : G, D = X + X) :
    ¬ IsOfFinAddOrder D := by
  intro h
  obtain ⟨n, hn, hzero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let k := n / 2
    rcases show n = k + k ∨ n = k + k + 1 from by unfold k; omega with he | ho
    · rw [he, add_nsmul] at hzero
      exact ih k (by unfold k; omega) (by omega) (hinj _ hzero (by simp [hD]))
    · rw [ho, add_nsmul, one_nsmul, add_nsmul] at hzero
      apply hnd
      exact ⟨-(k • D), by rw [← neg_add]; exact (neg_eq_of_add_eq_zero_right hzero).symm⟩

private theorem relation
    (hV : ∀ v : V, v + v = 0)
    (hinj : ∀ T : G, T + T = 0 → δ T = 0 → T = 0)
    (hD : δ D = 0) (hnd : ¬ ∃ X : G, D = X + X)
    (hE : ∀ T : G, T + T = 0 → δ E ≠ δ T)
    (a b : ℤ) (hz : a • D + b • E = 0) : a = 0 ∧ b = 0 := by
  generalize hsize : a.natAbs + b.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h0 : n = 0
    · omega
    let u := a / 2
    let v := b / 2
    have hb : b = v + v := by
      by_contra hne
      have ho : b = v + v + 1 := by unfold v at *; omega
      apply hE 0 (by simp)
      have he := congrArg δ hz
      rw [map_add, map_zsmul, hD, smul_zero, zero_add, map_zsmul, ho,
        add_zsmul, add_zsmul, one_zsmul, hV, zero_add] at he
      exact he
    have ha : a = u + u := by
      by_contra hne
      have ho : a = u + u + 1 := by unfold u at *; omega
      apply hnd
      refine ⟨-(u • D + v • E), ?_⟩
      rw [ho, hb, add_zsmul, add_zsmul, add_zsmul, one_zsmul] at hz
      rw [← neg_add]
      apply Eq.symm
      apply neg_eq_of_add_eq_zero_right
      calc
        _ = u • D + u • D + D + (v • E + v • E) := by abel
        _ = 0 := hz
    rw [ha, hb, add_zsmul, add_zsmul, add_add_add_comm] at hz
    have hker : δ (u • D + v • E) = 0 := by
      rw [map_add, map_zsmul, hD, smul_zero, zero_add, map_zsmul]
      rcases show v = v/2 + v/2 ∨ v = v/2 + v/2 + 1 from by omega with he | ho
      · rw [he, add_zsmul, hV]
      · exfalso
        apply hE _ hz
        rw [map_add, map_zsmul, hD, smul_zero, zero_add, map_zsmul, ho,
          add_zsmul, add_zsmul, one_zsmul, hV, zero_add]
    have hhalf := hinj _ hz hker
    have hsmall : u.natAbs + v.natAbs < n := by omega
    obtain ⟨hu,hv⟩ := ih _ hsmall u v hhalf rfl
    omega

/-- A descent class outside the image of the two-torsion distinguishes
E from the non-double D in the kernel, even modulo arbitrary torsion. -/
theorem torsion_combination
    (hV : ∀ v : V, v + v = 0)
    (hinj : ∀ T : G, T + T = 0 → δ T = 0 → T = 0)
    (hD : δ D = 0) (hnd : ¬ ∃ X : G, D = X + X)
    (hE : ∀ T : G, T + T = 0 → δ E ≠ δ T)
    (a b : ℤ) (ht : IsOfFinAddOrder (a • D + b • E)) :
    a = 0 ∧ b = 0 := by
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  rw [← natCast_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul] at hz
  obtain ⟨ha,hb⟩ := relation δ hV hinj hD hnd hE _ _ hz
  have hn' := Int.ofNat_ne_zero.mpr hn.ne'
  exact ⟨(Int.mul_eq_zero.mp ha).resolve_left hn', (Int.mul_eq_zero.mp hb).resolve_left hn'⟩

end Yamamura.Research.CriticalDescent

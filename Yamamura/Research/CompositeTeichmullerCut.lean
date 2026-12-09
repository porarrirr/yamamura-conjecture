import Mathlib

namespace Yamamura.Research.CompositeTeichmullerCut

/-- Arithmetic core of the conductor lifting capacity. The hypotheses
    come from LTE and the actual full-coset multiplicity theorem. -/
theorem lifting_capacity {n q u t f J : ℕ}
    (hf : q ^ u ≤ f) (hJ : q ^ (u - t) ≤ J)
    (hcap : (J + 1) * f ≤ n) :
    q ^ u * (q ^ (u - t) + 1) ≤ n := by
  calc
    q ^ u * (q ^ (u - t) + 1) ≤ f * (J + 1) :=
      Nat.mul_le_mul hf (Nat.add_le_add_right hJ 1)
    _ = (J + 1) * f := Nat.mul_comm _ _
    _ ≤ n := hcap

theorem lifting_capacity_impossible {n q u t f J : ℕ}
    (hf : q ^ u ≤ f) (hJ : q ^ (u - t) ≤ J)
    (hbad : n < q ^ u * (q ^ (u - t) + 1)) :
    ¬ (J + 1) * f ≤ n := by
  intro hcap
  exact (not_le_of_gt hbad) (lifting_capacity hf hJ hcap)

/-- Closure of the common kernel residue subgroup under multiplication. -/
theorem product_closure {R : Type*} [CommMonoid R] {a b : R} {h : ℕ}
    (ha : a ^ h = 1) (hb : b ^ h = 1) : (a * b) ^ h = 1 := by
  rw [mul_pow, ha, hb, one_mul]


/-- Exact hard mixed-square dimensions. -/
theorem hard_mixed_dimensions :
    891 ^ 2 = 793881 ∧
    3 * 2 ^ 18 ≤ 793881 ∧ 793881 < 7 * 2 ^ 17 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    1242 + 9 + 6 = 1257 ∧ 80 + 1 = 81 := by
  exact ⟨rfl, rfl⟩

end Yamamura.Research.CompositeTeichmullerCut

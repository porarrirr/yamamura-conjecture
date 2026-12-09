module

namespace Yamamura.Research.WeightedComplementaryWitness

public section

/-- Auxiliary kernel proof that one raised to any natural power is one. -/
theorem one_pow_nat (W : Nat) : (1 : Nat) ^ W = 1 := by
  induction W with
  | zero => rfl
  | succ w ih =>
      rw [Nat.pow_succ, ih, Nat.mul_one]

/-- Boolean form of the primewise complementary-pair identity. If the total
bit is one, exactly one side of a complementary pair is present; if it is zero,
the two sides agree. -/
theorem complementary_bit_identity (b t x : Bool) :
    xor (b && x) (b && xor x t) = (b && t) := by
  cases b <;> cases t <;> cases x <;> rfl

/-- Logical endgame of the weighted witness-product criterion. After the exact
product identity supplies the displayed inequality, a strict violation when
`K = 1` is impossible. -/
theorem weighted_witness_endgame {K B W rhs : Nat}
    (hineq : rhs ≤ K ^ W * B ^ 2) (hK : K = 1) (hviol : B ^ 2 < rhs) : False := by
  rw [hK, one_pow_nat W, Nat.one_mul] at hineq
  exact Nat.not_lt_of_ge hineq hviol

/-- Exact lower-bound arithmetic for the hard `n = 49` control. -/
theorem hard49_lower_bound_arithmetic :
    919 ^ 2 = 844561 ∧ 67999 * 170101 = 11566697899 := by
  exact ⟨rfl, rfl⟩

/-- Exact strict comparison in the actual `n = 99` weighted budget. -/
theorem actual99_weighted_budget_arithmetic :
    19 < 19 ^ 3 ∧ 19 ^ 3 = 6859 := by
  exact ⟨by decide, rfl⟩

/-- The displayed weights have total weight three, while the label degrees in
the binary example are `(2,1,0)`. -/
theorem actual99_weight_data :
    2 + 1 + 0 = 3 ∧ (2 : Nat) ≠ 0 := by
  exact ⟨rfl, by decide⟩

end

end Yamamura.Research.WeightedComplementaryWitness

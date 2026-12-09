module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PowerTraceModInput

/-- Power sums are Frobenius-invariant in `ZMod p`: `∑ xᵢ^p = ∑ xᵢ`. This is
the trace divisibility input for the power-trace layers of the relative norm
expansion. -/
public theorem sum_pow_card_eq_sum {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (x : ι → ZMod p) :
    ∑ i ∈ s, (x i) ^ p = ∑ i ∈ s, x i := by
  apply Finset.sum_congr rfl
  intro i _
  exact ZMod.pow_card (x i)

/-- Iterated Frobenius invariance: `x^(p^k) = x` in `ZMod p` for every `k`. -/
public theorem pow_card_pow_eq_self {p : ℕ} [Fact p.Prime] (x : ZMod p) (k : ℕ) :
    x ^ (p ^ k) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : p ^ (k + 1) = p ^ k * p := by rw [pow_succ]
    rw [hpow, pow_mul, ih]
    exact ZMod.pow_card x

/-- Hence every Frobenius power-sum collapses to the plain sum in `ZMod p`. -/
public theorem sum_pow_card_pow_eq_sum {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (x : ι → ZMod p) (k : ℕ) :
    ∑ i ∈ s, (x i) ^ (p ^ k) = ∑ i ∈ s, x i := by
  apply Finset.sum_congr rfl
  intro i _
  exact pow_card_pow_eq_self (x i) k

/-- Depth arithmetic for the lift-log expansion: `q^5 = q^2·q^3` and
`q^5 = q·q^4`. -/
public theorem depth_five_factorization (q : ℕ) :
    q ^ 5 = q ^ 2 * q ^ 3 ∧ q ^ 5 = q * q ^ 4 :=
  ⟨by ring, by ring⟩

end Yamamura.Research.PowerTraceModInput

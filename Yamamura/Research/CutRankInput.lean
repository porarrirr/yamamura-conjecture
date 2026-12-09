module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CutRankInput

/-- Odd residues modulo 8 are exactly `1, 3, 5, 7`: the mod-8 quarter-law
classification input for `C(M)`. -/
public theorem odd_mod_eight_classification {c : ℕ} (h : Odd c) :
    c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by
  rcases h with ⟨t, rfl⟩
  have : (2 * t + 1) % 8 = 1 ∨ (2 * t + 1) % 8 = 3 ∨ (2 * t + 1) % 8 = 5 ∨ (2 * t + 1) % 8 = 7 := by
    omega
  exact this

/-- In `ZMod 2` every element is self-inverse: `x + x = 0`, the characteristic-2
input behind the `𝔽₂` valuation matrix algebra. -/
public theorem zmod_two_self_inverse (x : ZMod 2) :
    x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
  have hx : x + x = 2 * x := by ring
  rw [hx, h2, zero_mul]

/-- Every element of `ZMod 2` is idempotent: `x² = x`. -/
public theorem zmod_two_idempotent (x : ZMod 2) :
    x ^ 2 = x := by
  fin_cases x <;> rfl

/-- Bipartite double counting: summing a matrix by rows equals summing by
columns, the incidence-counting input for the cancellation graph bounds. -/
public theorem bipartite_sum_comm {ι κ M : Type*} [AddCommMonoid M]
    (s : Finset ι) (t : Finset κ) (f : ι → κ → M) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j :=
  Finset.sum_comm

end Yamamura.Research.CutRankInput

import Mathlib

/-! Algebraic input for finite-digit squareclass transport.
The stated first formal goals are the prefix and quotient lemmas:
congruence lifting across digit templates and nonsingular quotient
retention modulo `K²`. The pointwise prime selector remains a
mathematical obligation. -/

namespace Yamamura.Research.FiniteDigitTransport

/-- Prefix lemma: congruence modulo a higher power transports to every
lower digit — the leading `p`-adic denominator prefix controls all
shallower digits. -/
theorem prefix_transport {R : Type*} [CommRing R] (I : Ideal R) (k : ℕ) (x y : R)
    (h : x - y ∈ I ^ (k + 1)) : x - y ∈ I ^ k := by
  exact Ideal.pow_le_pow_right (Nat.le_add_right k 1) h

/-- Quotient retention: a congruence of products descends to the
nonsingular quotient factor `s·(a−b)` — the `G_n/S` bit input. -/
theorem quotient_retention {R : Type*} [CommRing R] (s a b t : R)
    (h : s * a - s * b ∈ Ideal.span {t}) :
    s * (a - b) ∈ Ideal.span {t} := by
  have e : s * (a - b) = s * a - s * b := by ring
  rw [e]
  exact h

/-- Depth lifting: membership at depth `k+1` transports to depth `k`
through the nonsingular quotient factor unchanged. -/
theorem depth_factor_transport {R : Type*} [CommRing R] (s a b : R)
    (I : Ideal R) (k : ℕ) (h : s * (a - b) ∈ I ^ (k + 1)) :
    s * (a - b) ∈ I ^ k :=
  Ideal.pow_le_pow_right (Nat.le_add_right k 1) h

/-- Exact template dimensions of the transport replay. -/
theorem template_dimensions :
    (115 : ℕ) ^ 2 = 13225 ∧ (1281 : ℕ) ^ 2 = 1640961 ∧ 9 < 3279 := by
  exact ⟨rfl, rfl, by decide⟩

end Yamamura.Research.FiniteDigitTransport

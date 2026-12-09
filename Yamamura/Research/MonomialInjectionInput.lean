module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.MonomialInjectionInput

/-- Single-prime exponent vectors inject into products: `p^a = p^b` forces
`a = b` for prime `p`. This is the unique-factorization input behind the
monomial counting bound. -/
public theorem pow_inj_of_prime_base {p a b : ℕ} (hp : p.Prime) (h : p ^ a = p ^ b) :
    a = b := by
  have hfact : ∀ k : ℕ, (p ^ k).factorization p = k := by
    intro k
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp]
    simp
  have ha := hfact a
  rw [h] at ha
  exact ha.symm.trans (hfact b)

/-- The binomial symmetry input: `choose(t+k, k) = choose(t+k, t)`, the stars-
and-bars index symmetry for monomial counting. -/
public theorem choose_symm_input {t k : ℕ} :
    Nat.choose (t + k) k = Nat.choose (t + k) t := by
  have h1 : t + k - t = k := by omega
  have h2 := Nat.choose_symm (show t ≤ t + k by omega)
  rw [h1] at h2
  exact h2

/-- Odd residues are evenly spaced: the difference of two odd naturals is even,
the spacing input for the odd representative count modulo `q^m`. -/
public theorem odd_sub_even {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : b ≤ a) :
    Even (a - b) := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  use u - v
  omega

end Yamamura.Research.MonomialInjectionInput

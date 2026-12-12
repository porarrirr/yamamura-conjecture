module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.LteValuationInput

/-- The lcm divisibility input: `lcm(a,b)` divides `e` exactly when both do.
Behind the `lcm(2, ord_q(p)) ∣ e` residue-degree constraint. -/
public theorem lcm_dvd_iff_dvd {a b e : ℕ} :
    Nat.lcm a b ∣ e ↔ a ∣ e ∧ b ∣ e := by
  constructor
  · intro h
    exact ⟨dvd_trans (Nat.dvd_lcm_left a b) h, dvd_trans (Nat.dvd_lcm_right a b) h⟩
  · rintro ⟨ha, hb⟩
    exact Nat.lcm_dvd ha hb

/-- An even integer valuation difference is twice an integer: the signed
extraction input. -/
public theorem even_int_extraction {e : ℤ} (h : Even e) :
    ∃ k : ℤ, e = 2 * k := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k, by ring⟩

/-- Additivity of prime factorization across products: the valuation
multiplicativity input `v_p(ab) = v_p(a) + v_p(b)` for the norm valuation
divisibility analysis. -/
public theorem factorization_mul_add {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]
  rfl

/-- The valuation of a prime power is the exponent: `v_p(p^k) = k`. -/
public theorem factorization_prime_pow_self {p k : ℕ} (hp : p.Prime) :
    (p ^ k).factorization p = k := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp]
  simp

end Yamamura.Research.LteValuationInput

module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.RamifiedUnitNormInput

/-- The norm of the cyclotomic uniformizer: since `Φ_{p^(k+1)}(X) = ∏ (X - ζ^j)`,
evaluating at `1` is exactly the norm `N(1 - ζ)`, and it equals `p`. -/
public theorem cyclotomic_prime_pow_eval_one {R : Type*} [CommRing R] {p : ℕ} (k : ℕ)
    [Fact p.Prime] :
    (Polynomial.cyclotomic (p ^ (k + 1)) R).eval 1 = p :=
  Polynomial.eval_one_cyclotomic_prime_pow k

/-- The degree `φ(p^(k+1)) = p^k (p - 1)` of the totally ramified cyclotomic
uniformizer extension. -/
public theorem totient_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ (k + 1)).totient = p ^ k * (p - 1) :=
  Nat.totient_prime_pow hp (Nat.succ_pos k)

/-- For odd `p` the cyclotomic degree is even, the evenness entering the
ramified unit-norm-square argument. -/
public theorem even_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    Even (p ^ (k + 1)).totient := by
  rw [totient_prime_pow hp]
  have hp1 : Even (p - 1) := by
    rcases hpodd with ⟨t, ht⟩
    use t
    omega
  exact hp1.mul_left _

/-- The even-degree norm sign is trivial: `(-1)^φ(p^(k+1)) = 1`. -/
public theorem neg_one_pow_totient_prime_pow {R : Type*} [Ring R] {p k : ℕ}
    (hp : p.Prime) (hpodd : Odd p) :
    (-1 : R) ^ (p ^ (k + 1)).totient = 1 :=
  (even_totient_prime_pow hp hpodd).neg_one_pow

end Yamamura.Research.RamifiedUnitNormInput

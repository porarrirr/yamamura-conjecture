module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.SquareExponentInput

/-- For odd `t`, the exponent shift `t² − 1` is even: the parity input behind
the automatic squareness of coprime-square conductor blocks. -/
public theorem even_sq_sub_one_of_odd {t : ℕ} (h : Odd t) :
    Even (t ^ 2 - 1) := by
  rcases h with ⟨u, rfl⟩
  use 2 * u * u + 2 * u
  ring_nf
  omega

/-- Evenness propagates through products: if the shift is even, every weighted
exponent `φ(d)·(t²−1)` is even. -/
public theorem even_mul_of_even_left {a b : ℕ} (h : Even a) :
    Even (a * b) :=
  h.mul_right b

/-- Every even power is a square: `x^(2k) = (x^k)²`. This is the algebraic
reason the mixed conductor blocks are nonzero squares regardless of the old
conductor's singularity. -/
public theorem isSquare_pow_two_mul {M : Type*} [CommMonoid M] (x : M) (k : ℕ) :
    IsSquare (x ^ (2 * k)) := by
  use x ^ k
  rw [mul_comm 2 k, pow_mul, pow_two]

/-- A residue raised to an even exponent is a square: combining the parity and
power inputs. -/
public theorem isSquare_pow_of_even_exponent {M : Type*} [CommMonoid M] (x : M) {e : ℕ}
    (he : Even e) :
    IsSquare (x ^ e) := by
  rcases he with ⟨k, rfl⟩
  use x ^ k
  rw [pow_add]

end Yamamura.Research.SquareExponentInput

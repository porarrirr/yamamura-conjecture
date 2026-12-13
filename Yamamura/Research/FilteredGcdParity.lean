module

public import Mathlib.Data.Nat.Factorization.Basic

/-! A pointwise gcd cut in the presence of factors whose depths are even
at the primes relevant to the cut. -/

public section
namespace Yamamura.Research.FilteredGcdParity

/-- Remove the common gcd depth. At primes where the other packet is even,
the oddness of the full product is exactly oddness on either reduced side. -/
theorem odd_mul_iff_gcd_cut {u v w p : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (he : Even (w.factorization p)) :
    Odd ((u * v * w).factorization p) ↔
      Odd ((u / u.gcd v).factorization p) ∨
        Odd ((v / u.gcd v).factorization p) := by
  simp only [Nat.factorization_mul (mul_ne_zero hu hv) hw, Nat.factorization_mul hu hv,
    Nat.factorization_div (Nat.gcd_dvd_left u v),
    Nat.factorization_div (Nat.gcd_dvd_right u v), Nat.factorization_gcd hu hv,
    Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.inf_apply, Nat.odd_iff]
  rw [Nat.even_iff] at he
  omega

/-- If the full product is square, each parity in a filtered prime column
equals the parity of its shared minimum depth. -/
theorem parity_eq_gcd_of_square {u v w p : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hp : p.Prime) (he : Even (w.factorization p))
    (hs : IsSquare (u * v * w)) :
    (u.factorization p) % 2 = ((u.gcd v).factorization p) % 2 ∧
      (v.factorization p) % 2 = ((u.gcd v).factorization p) % 2 := by
  have h := (Nat.isSquare_iff_even_factorization.mp hs) p hp
  rw [Nat.factorization_mul (mul_ne_zero hu hv) hw, Nat.factorization_mul hu hv] at h
  simp only [Finsupp.add_apply, Nat.even_iff] at h
  rw [Nat.even_iff] at he
  simp only [Nat.factorization_gcd hu hv, Finsupp.inf_apply]
  omega

end Yamamura.Research.FilteredGcdParity

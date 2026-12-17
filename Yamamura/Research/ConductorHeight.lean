module

public import Yamamura.Research.ConductorPeriodShift
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Reducing the height in a full-product test

The band is always tested at the original degree. Only the exponent in
the residue is reduced. In particular the smaller index need not lie in
the band, or even be a square.
-/

@[expose] public section
namespace Yamamura.Research.ConductorPeriodShift

open Polynomial Finset OddSquare

/-- Only the small index s enters the nonsquare check. -/
theorem detects_of_reduction {m p s : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (band : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (he : m^2 ≡ s [MOD p-1])
    (hs : ¬ IsSquare (3 * (2^s + 1) : ZMod p)) : Detects m p := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo := two_unit (p := p) (by omega)
  have hf := ZMod.pow_card_sub_one_eq_one htwo
  refine ⟨hp,h5,band,?_⟩
  rw [pow_eq_pow_mod _ hf, show m^2 % (p-1) = s % (p-1) from he, ← pow_eq_pow_mod s hf]
  exact hs

/-- If a row isolates one factor among the divisors of the reduced
index, it detects the entire discriminant at the original square degree. -/
theorem Row.detects_of_height {m i p s : ℕ} (hs : Odd s)
    (row : Row (m^2) (s.divisors.erase 1) i p) (hi : i ∈ s.divisors.erase 1)
    (he : m^2 ≡ s [MOD p-1]) : Detects m p := by
  let : Fact p.Prime := ⟨row.prime⟩
  have hp := row.large
  apply detects_of_reduction row.prime hp row.band he
  let A := ∏ d ∈ s.divisors.erase 1, eval (-2 : ZMod p) (cyclotomic d (ZMod p))
  have hn : ¬ IsSquare A := by
    apply nonsquare_of_minus hp
    unfold A
    rw [← prod_pow, prod_eq_single_of_mem i hi]
    · rw [row.signs i hi, ite_eq_left rfl]
    · intro j hj hji
      rw [row.signs j hj, ite_eq_right hji]
  have hA : A * ((-2 : ZMod p) - 1) = -(2 : ZMod p)^s - 1 := by
    unfold A
    rw [← eval_prod, prod_cyclotomic_eq_geom_sum hs.pos, eval_finsetSum]
    simp only [eval_pow, eval_X, geom_sum_mul, hs.neg_pow]
  have hthree : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rintro ⟨z,hz⟩
  apply hn
  refine ⟨z / 3, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hthree hthree), ← hz]
  linear_combination -3 * hA

/-- At the 70,306-bit degree only the exponent 3^6 has to be used for
the sign. The unequal band endpoints and exponent reduction are exact. -/
theorem ternary_height : Detects (3^22179) 47 := by
  let : Fact (Nat.Prime 47) := ⟨by decide⟩
  apply detects_of_reduction (s := 3^6) (by decide) (by decide)
  · exact ⟨12657, by decide, by decide +kernel⟩
  · decide +kernel
  · exact nonsquare_of_minus (by decide) (by decide +kernel)

/-- A full symmetric-group conclusion, including the initial example at a=0. -/
theorem ternary_symmetric (a : ℕ) :
    ¬ IsSquare (truncatedLog ((3^22179 * 47^a)^2)).discr ∧
    Nonempty ((truncatedLog ((3^22179 * 47^a)^2)).Gal ≃*
      Equiv.Perm (Fin ((3^22179 * 47^a)^2))) :=
  ternary_height.tower (by decide +kernel) a

end Yamamura.Research.ConductorPeriodShift

module

public import Yamamura.Research.ResidualParity
public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.SecondBandSingleConductor
import Mathlib.Tactic.IntervalCases

/-! A square total overlap (including 1) cannot hide a nonsquare
individual layer. All conductor factors refer to the fixed polynomial. -/

public section
namespace Yamamura.Research.SquareOverlapDiscriminant

open Polynomial ClearedTruncatedLog ResidualParity TruncatedLogConductorProduct

theorem left_square_of_square_overlap {a b r s : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) (hD : IsSquare (r.gcd s))
    (hw : IsSquare ((a*a*r)*(b*b*s))) : IsSquare (a*a*r) := by
  have hu : IsSquare (r / r.gcd s) := by
    rw [Nat.isSquare_iff_even_factorization]
    intro p hp
    by_contra he
    exact (residual_criterion ha hb hr hs).mpr
      ⟨p,hp,Or.inl (Nat.not_even_iff_odd.mp he)⟩ hw
  have hr' := hu.mul hD
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hr'
  exact (show IsSquare (a*a) from ⟨a,rfl⟩).mul hr'

private theorem conductors {q : ℕ} (hq : q.Prime) :
    (q^2).divisors.erase 1 = {q,q^2} := by
  ext d
  simp only [Finset.mem_erase,Nat.mem_divisors_prime_pow hq,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hne,j,hj,rfl⟩
    interval_cases j
    · simp at hne
    · exact Or.inl (pow_one q)
    · exact Or.inr rfl
  · have hq1 : 1 < q := hq.one_lt
    rintro (hd | hd)
    · rw [hd]
      exact ⟨hq.ne_one,1,by decide,(pow_one q).symm⟩
    · rw [hd]
      exact ⟨by nlinarith,2,le_rfl,rfl⟩

theorem prime_square_of_individual_nonsquare {q a b r s : ℕ}
    (hq : q.Prime) (ho : Odd q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hD : IsSquare (r.gcd s))
    (hR : (cyclotomic q ℤ).resultant (integralPoly (q^2) (denominator (q^2))) =
      ((a*a*r : ℕ) : ℤ))
    (hS : (cyclotomic (q^2) ℤ).resultant (integralPoly (q^2) (denominator (q^2))) =
      ((b*b*s : ℕ) : ℤ))
    (hns : ¬ IsSquare ((cyclotomic q ℤ).resultant (integralPoly (q^2) (denominator (q^2)))) ∨
      ¬ IsSquare ((cyclotomic (q^2) ℤ).resultant (integralPoly (q^2) (denominator (q^2))))) :
    ¬ IsSquare (Yamamura.truncatedLog (q^2)).discr := by
  intro hdisc
  have hW := conductorProduct_isSquare_of_discr_isSquare (pow_two q) ho hdisc
  have hne : q ≠ q^2 := by have hh := hq.one_lt; nlinarith
  have hw : conductorProduct (q^2) = (((a*a*r)*(b*b*s) : ℕ) : ℤ) := by
    unfold conductorProduct
    rw [conductors hq,Finset.prod_pair hne,hR,hS]
    push_cast
    rfl
  rw [hw,Int.cast_natCast] at hW
  have hW' := Rat.isSquare_natCast_iff.mp hW
  rcases hns with hleft | hright
  · rw [hR,Int.isSquare_natCast_iff] at hleft
    exact hleft (left_square_of_square_overlap ha hb hr hs hD hW')
  · rw [hS,Int.isSquare_natCast_iff] at hright
    apply hright
    rw [Nat.gcd_comm] at hD
    rw [mul_comm] at hW'
    exact left_square_of_square_overlap hb ha hs hr hD hW'

/-- An unconditional actual discriminant witness from the lower conductor
at 3 whenever the total overlap is known to be square. -/
theorem prime_square_of_lower_three {q e a b r s : ℕ}
    (hq : q.Prime) (ho : Odd q) (hq2 : 2 < q) (hq3 : q % 3 = 2)
    (he : 0 < e) (hl : 2*3^e ≤ q^2) (hu : q^2 < 3*3^e)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hD : IsSquare (r.gcd s))
    (hR : (cyclotomic q ℤ).resultant (integralPoly (q^2) (denominator (q^2))) =
      ((a*a*r : ℕ) : ℤ))
    (hS : (cyclotomic (q^2) ℤ).resultant (integralPoly (q^2) (denominator (q^2))) =
      ((b*b*s : ℕ) : ℤ)) : ¬ IsSquare (Yamamura.truncatedLog (q^2)).discr :=
  prime_square_of_individual_nonsquare hq ho ha hb hr hs hD hR hS
    (Or.inl (SecondBandSingleConductor.lower_three_not_square hq hq2 hq3 he hl hu))

end Yamamura.Research.SquareOverlapDiscriminant

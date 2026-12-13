module

public import Yamamura.Research.ActualKernelBound
public import Yamamura.Research.TruncatedLogConductorProduct

/-! Conditional endpoint for prime-square degrees with a small nonsquare
overlap. The analytic hypotheses and the exact overlapping factorisation
are explicit. This does not assert the existence of such an overlap. -/

public section
namespace Yamamura.Research.CheapKernel

open Polynomial ClearedTruncatedLog EffectiveGrhNonsquare TruncatedLogConductorProduct

private theorem prime_square_conductors {q : ℕ} (hq : q.Prime) :
    (q^2).divisors.erase 1 = {q,q^2} := by
  ext d
  simp only [Finset.mem_erase, Nat.mem_divisors_prime_pow hq, Finset.mem_insert, Finset.mem_singleton]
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

theorem prime_square_discr_of_small_nonsquare_overlap
    (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {q a b r s : ℕ} (hq : q.Prime) (ho : Odd q) (hq0 : 1284239 ≤ q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hns : ¬ IsSquare (r.gcd s)) (hsmall : r.gcd s ≤ (q^2)^2)
    (haR : (cyclotomic q ℤ).resultant (integralPoly (q^2) (denominator (q^2))) =
      ((a*a*r : ℕ) : ℤ))
    (hbS : (cyclotomic (q^2) ℤ).resultant (integralPoly (q^2) (denominator (q^2))) =
      ((b*b*s : ℕ) : ℤ))
    (h4 : (cyclotomic q ℤ).resultant (integralPoly (q^2) (denominator (q^2))) % 4 = 1) :
    ¬ IsSquare (Yamamura.truncatedLog (q^2)).discr := by
  intro hdisc
  have hW := conductorProduct_isSquare_of_discr_isSquare (pow_two q) ho hdisc
  have hqne : q ≠ q^2 := by
    have hh := hq.one_lt
    nlinarith
  have hw : conductorProduct (q^2) = (((a*a*r)*(b*b*s) : ℕ) : ℤ) := by
    unfold conductorProduct
    rw [prime_square_conductors hq, Finset.prod_pair hqne, haR, hbS]
    push_cast
    rfl
  have hn := Nat.pow_le_pow_left hq0 2
  rw [hw, Int.cast_natCast] at hW
  exact (no_small_nonsquare_overlap hS hGM hn
    (Nat.Prime.not_prime_pow (by decide : 2 ≤ (2 : ℕ))) (by omega)
    ha hb hr hs hns hsmall h4 haR) (Rat.isSquare_natCast_iff.mp hW)

end Yamamura.Research.CheapKernel

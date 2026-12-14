module

public import Yamamura.Research.ComplexConjugation
public import Yamamura.Research.LongPrimeLocalDegree
import all Yamamura.Research.LongPrimeLocalDegree
import Mathlib.FieldTheory.IsRealClosed.Real

public noncomputable section
open Polynomial
namespace Yamamura.Research.SmallLift

/-- For an even truncation, any putative proper factors have odd degree
by the two local slopes, hence have real roots. -/
theorem irreducible_even (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (ho : q % 2 = 1)
    (hlo : q < 2 * m) (hhi : 2 * m < 2 * q) :
    Irreducible (truncatedLog (2 * m)) := by
  have hd := LongPrimeLocalDegree.truncation_natDegree (n := 2 * m) (by omega)
  have hn : 0 < (truncatedLog (2 * m)).natDegree := by omega
  refine ⟨not_isUnit_of_natDegree_pos _ hn, ?_⟩
  intro a b hab
  have hF0 : truncatedLog (2 * m) ≠ 0 := ne_zero_of_natDegree_gt hn
  have hab0 : a*b ≠ 0 := hab ▸ hF0
  have ha0 := left_ne_zero_of_mul hab0
  have hb0 := right_ne_zero_of_mul hab0
  by_contra! hnu
  have ha : 0 < a.natDegree := Nat.pos_of_ne_zero fun h =>
    hnu.1 (LongPrimeLocalDegree.isUnit_of_natDegree_zero ha0 h)
  have hb : 0 < b.natDegree := Nat.pos_of_ne_zero fun h =>
    hnu.2 (LongPrimeLocalDegree.isUnit_of_natDegree_zero hb0 h)
  have hodd : Odd a.natDegree := by
    have hdich := @LongPrimeLocalDegree.factor_degree_dichotomy (2*m) q ⟨hq⟩ hlo hhi a b hab ha hb
    rw [Nat.odd_iff]
    omega
  let φ := algebraMap ℚ ℝ
  let A := a.map φ
  have hAd : A.natDegree = a.natDegree := natDegree_map_eq_of_injective φ.injective a
  obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := A) (hAd ▸ hodd)
  have hx0 : A.eval x = 0 := hx
  have hroot : aeval x (truncatedLog (2 * m)) = 0 := by
    rw [hab, map_mul]
    have hz : aeval x a = 0 := by
      rw [← eval_map_algebraMap]
      exact hx0
    rw [hz, zero_mul]
  have hpos := ComplexConjugation.truncatedLog_eval_pos_of_even hm x
  change 0 < aeval x (truncatedLog (2 * m)) at hpos
  exact hpos.ne' hroot

end Yamamura.Research.SmallLift


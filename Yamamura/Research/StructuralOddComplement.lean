module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Yamamura.Research.StructuralOddFactor
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open Polynomial
open scoped Classical

namespace Yamamura.Research.StructuralOdd

/-- An irreducible quadratic cannot acquire a root in an odd-degree
extension. This variant allows the split complement to be achieved only
after an odd-degree base change. -/
theorem irreducible_quadratic_map_of_odd_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (q : K[X])
    (hq : Irreducible q) (hd : q.natDegree = 2) (hodd : Odd (Module.finrank K L)) :
    Irreducible (q.map (algebraMap K L)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_map_eq_of_injective (algebraMap K L).injective, hd]; decide) ?_
  intro x hx
  change (q.map (algebraMap K L)).eval x = 0 at hx
  rw [eval_map_algebraMap] at hx
  have hm := congrArg natDegree (minpoly.Irreducible.eq_minpoly hq hx)
  rw [hd, natDegree_C_mul (leadingCoeff_ne_zero.mpr hq.ne_zero)] at hm
  have hdiv : 2 ∣ Module.finrank K L := hm ▸ minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x)
  obtain ⟨a,ha⟩ := hdiv
  obtain ⟨b,hb⟩ := hodd
  omega

/-- A quadratic factor with a complement whose splitting field is
odd-degree already gives a transposition, whether or not the complement
splits over the starting field. -/
theorem exists_global_swap_of_odd_complement {K : Type*} [Field K]
    (q r : K[X]) (hr0 : r ≠ 0) (hqI : Irreducible q) (hqS : q.Separable)
    (hqD : q.natDegree = 2) (hodd : Odd (Module.finrank K r.SplittingField)) :
    ∃ g : (q*r).Gal, (globalAction (q*r) g).IsSwap := by
  let L := r.SplittingField
  let φ := algebraMap K L
  exact exists_global_swap_of_quadratic_factor (L:=L) (q*r) (q.map φ) (r.map φ)
    (Polynomial.map_mul φ) ((Polynomial.map_ne_zero_iff φ.injective).mpr hr0)
    (irreducible_quadratic_map_of_odd_finrank q hqI hqD hodd) hqS.map
    (by rw [natDegree_map_eq_of_injective φ.injective, hqD]) (SplittingField.splits r)


end Yamamura.Research.StructuralOdd

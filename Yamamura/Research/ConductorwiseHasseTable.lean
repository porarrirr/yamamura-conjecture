import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Basic

namespace Yamamura.Research.ConductorwiseHasseTable

/-- The diagonal negative-count reconstruction at dyadic precision.
r is the rank, c the characteristic norm mod 8, f the exponent of
5 in the (−1,5) determinant coordinates. -/
def hasseNegative (r c f : ℕ) : Bool :=
  decide (2≤(r+4*f+8-c)%8/2)

theorem characteristic_U :
    ∀ (r : Fin 8) (squarefree eta twoCharacter : Fin 2),
    hasseNegative r.val ((r.val+4*(squarefree.val+eta.val))%8)
        ((eta.val+twoCharacter.val)%2) =
      decide ((squarefree.val+twoCharacter.val)%2=1) := by decide

theorem characteristic_V :
    ∀ (r : Fin 8) (eta : Fin 2),
    hasseNegative r.val (4*eta.val) eta.val =
      decide (2≤r.val/2) := by decide

theorem odd_products_cancel_at_prime_square_top :
    ∀ a : Fin 4,
      let q := 2*a.val+1
      let r := q*(q-1)
      let twoCharacter := if q=3 ∨ q=5 then 1 else 0
      hasseNegative r (r%8) twoCharacter =
        (decide (2≤(r/2)%4) : Bool) := by decide

theorem composite_top_two_odd_places :
    hasseNegative 4 4 0=false ∧ hasseNegative 4 0 0=true := by decide

end Yamamura.Research.ConductorwiseHasseTable

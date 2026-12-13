module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace Yamamura.Research.DoubledVisibility

/-- The squared Weil inequality that a vanishing relative word would force is
strictly false throughout the doubled range. The character-sum input and the
Hilbert-symbol link are separate paper arguments. -/
theorem doubled_cutoff {q m : ℤ} (hq : 5 ≤ q) (hm : 1 ≤ m)
    (hb : 2*m ≤ q^2 - 2*q + 3) :
    (m-1)^2 * (2*m*q^2+1) < (m * (q^2-q-1) + 1)^2 := by
  have hdiff : (m * (q^2-q-1) + 1)^2 - (m-1)^2 * (2*m*q^2+1) =
      m * (q * (q-1)^2 + (q^2 - 2*q + 3 - 2*m) * (q^2*m-q)) := by ring
  have h1 : 0 < m := by omega
  have h2 : 0 < q := by omega
  have h3 : 0 < q-1 := by omega
  have h4 : 0 ≤ q^2 - 2*q + 3 - 2*m := by omega
  have h5 : 0 ≤ q^2*m - q := by
    nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hm)]
  apply sub_pos.mp
  rw [hdiff]
  positivity

end Yamamura.Research.DoubledVisibility

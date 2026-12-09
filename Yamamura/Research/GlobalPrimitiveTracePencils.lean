import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Yamamura.Research.GlobalPrimitiveTracePencils

theorem unramified_content (a b : ℕ) :
    min (2*a) (2*b) = 2 * min a b := by omega

theorem ramified_content (a b : ℕ) :
    min (2*a) (2*b+1) = 2 * min a b + if b < a then 1 else 0 := by
  split <;> omega

/-- The deep layers are the terminal interval (j=a-k). -/
theorem deep_cut (a j : ℕ) (c : ℤ) (hj : j ≤ a) :
    (a : ℤ) - 2 * (j : ℤ) + 2 ≤ c ↔
      2 * ((a-j : ℕ) : ℤ) + 2 ≤ (a : ℤ) + c := by
  omega

theorem strict_on_earlier_layers {p t j : ℕ} (hp : 3 ≤ p) (ht : t < j) :
    p ^ j < 2 * ((p-1) * p ^ (j-1)) + p ^ t := by
  have hp' : p < 2 * (p-1) := by omega
  have hj : j = (j-1)+1 := by omega
  have hp0 : 0 < p ^ (j-1) := pow_pos (by omega) _
  calc
    p ^ j = p ^ (j-1) * p := by conv_lhs => rw [hj]; rw [pow_succ]
    _ < p ^ (j-1) * (2 * (p-1)) := Nat.mul_lt_mul_of_pos_left hp' hp0
    _ ≤ _ := by
      rw [show p ^ (j-1) * (2*(p-1)) = 2 * ((p-1) * p ^ (j-1)) by ring]
      omega

theorem pow_beats_linear {p : ℕ} (hp : 3 ≤ p) (b : ℕ) :
    2*b+1 ≤ p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    calc
      2*(b+1)+1 ≤ 3*(2*b+1) := by omega
      _ ≤ p^b * p := Nat.mul_le_mul hp ih |> fun h => by
        simpa [Nat.mul_comm] using h

theorem strict_on_later_layers {p b : ℕ} (hp : 3 ≤ p) (hb : 0 < b) :
    2*(p-1)*b + p < p^(b+1) := by
  have hp0 : 0 < p := by omega
  have h := Nat.mul_le_mul_right p (pow_beats_linear hp b)
  rw [pow_succ]
  have h₀ : p - 1 + 1 = p := by omega
  have he : 2*(p-1)*b+p+2*b = (2*b+1)*p := by
    calc
      _ = 2*(p-1+1)*b+p := by ring
      _ = _ := by rw [h₀]; ring
  exact lt_of_lt_of_le (by omega) h

end Yamamura.Research.GlobalPrimitiveTracePencils

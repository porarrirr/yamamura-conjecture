import Mathlib

namespace Yamamura.Research.AlternatingSmithCompression

-- Elementary candidate only; no Smith-module or discriminant bridge.
theorem square_sub_parity (z : ℤ) :
    z^2 = z % 2 + 4 * ((z / 2)^2 + (z / 2)*(z % 2)) := by
  have h : z = 2 * (z / 2) + z % 2 := by omega
  have hr : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hr with h0 | h1
  · calc
      z^2 = (2 * (z / 2) + z % 2)^2 := congrArg (fun a : ℤ => a^2) h
      _ = _ := by rw [h0]; ring
  · calc
      z^2 = (2 * (z / 2) + z % 2)^2 := congrArg (fun a : ℤ => a^2) h
      _ = _ := by rw [h1]; ring

theorem parity_add (a b : ℕ) :
    a % 2 + b % 2 = (a+b) % 2 + 2 * ((a % 2)*(b % 2)) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [ha, hb] <;> omega

end Yamamura.Research.AlternatingSmithCompression

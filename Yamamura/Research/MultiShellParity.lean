module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.MultiShellParity

/-- The universal outer-shell discriminant valuation is even at every odd prime:
`p^r(p-1)(r+1)` is even and so is the subtracted `p^r-1` term. -/
public theorem outer_shell_discriminant_valuation_even
    {p r : ℕ} (hpodd : Odd p) :
    Even (((p : ℤ) ^ r * ((p : ℤ) - 1) * (r + 1)) - ((p : ℤ) ^ r - 1)) := by
  have hpz : Odd (p : ℤ) := hpodd.natCast
  have hpm1 : Even ((p : ℤ) - 1) := hpz.sub_odd odd_one
  have hfirst0 : Even ((p : ℤ) ^ r * ((p : ℤ) - 1)) := hpm1.mul_left _
  have hfirst : Even ((p : ℤ) ^ r * ((p : ℤ) - 1) * (r + 1)) := hfirst0.mul_right _
  have hsecond : Even ((p : ℤ) ^ r - 1) := hpz.pow.sub_odd odd_one
  rcases hfirst with ⟨u, hu⟩
  rcases hsecond with ⟨v, hv⟩
  use u - v
  rw [hu, hv]
  ring

/-- In particular twice the same shell valuation is divisible by four. -/
public theorem twice_outer_shell_valuation_even_twice
    {p r : ℕ} :
    Even (2 * ((((p : ℤ) ^ r * ((p : ℤ) - 1) * (r + 1)) - ((p : ℤ) ^ r - 1)))) :=
  even_two_mul _

end Yamamura.Research.MultiShellParity

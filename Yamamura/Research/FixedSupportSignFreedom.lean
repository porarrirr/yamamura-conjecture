module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace Yamamura.Research.FixedSupportSignFreedom

/-- All integer-polynomial data on a constant pencil, including weighted
jets, agree at a shift divisible by any prescribed modulus. -/
theorem eval_congr_zero {M c : ℤ} (hc : M ∣ c) (P : Polynomial ℤ) :
    Int.ModEq M (P.eval c) (P.eval 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using
      (Int.ModEq.refl a).mul ((Int.modEq_zero_iff_dvd.mpr hc).pow n)

def ch (p : ℕ) (a : ℤ) : ℤ :=
  if (a^((p-1)/2)) % (p:ℤ) = 1 then 1 else -1

def row (p : ℕ) (x y d₁ d₂ : ℤ) : ℤ × ℤ :=
  (ch p (-d₁*d₂), ch p (-d₁*d₂*(1-x)*(1-y)))

/-- Exact angular square residues and both Hasse characters of the four
rows used by the fixed-support CRT construction. -/
theorem exact_rows :
    row 151 124 44 3 126 = (-1,-1) ∧
    row 151 81 98 111 125 = (1,1) ∧
    row 251 123 94 83 174 = (-1,-1) ∧
    row 251 219 249 37 13 = (1,-1) ∧
    ch 151 (68*3*126) = 1 ∧ ch 151 (150*111*125) = 1 ∧
    ch 251 (39*83*174) = 1 ∧ ch 251 (185*37*13) = 1 := by
  decide +kernel

end Yamamura.Research.FixedSupportSignFreedom

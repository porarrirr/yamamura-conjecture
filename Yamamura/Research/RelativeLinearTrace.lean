import Mathlib

namespace Yamamura.Research.RelativeLinearTrace

/-- Algebraic core only: synchronized relative trace and product differences. -/
theorem four_factor_identity {R : Type*} [CommRing R] (a b c d : R) :
    (a - c) * (a - d) * (b - c) * (b - d) =
      (a*b-c*d)^2 - (a+b-c-d)*(a*b-c*d)*(a+b) +
        a*b*(a+b-c-d)^2 := by
  ring

/-- Linear trace product contains the squared trace product as a multiple. -/
theorem trace_square_factor {R : Type*} [CommRing R] (r s : R) :
    r * s ^ 2 = (r * s) * s := by
  ring


/-- Exact first q-adic stripping dimensions. -/
theorem qadic_stripping_dimensions :
    3 * (5 - 1) + 2 = 14 ∧ 5 * (3 * 5 + 1) = 80 := by
  exact ⟨rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    296 + 4 = 300 := by
  rfl

end Yamamura.Research.RelativeLinearTrace

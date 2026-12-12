module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

namespace Yamamura.Research.GlobalTamePairJacobi

/-- Removing the other collision primes squared does not change the
unit character at a given component. -/
theorem square_removed {r : ℤ} {p : ℕ} (h : r.gcd p=1) (u : ℤ) :
    jacobiSym (r^2*u) p=jacobiSym u p := by
  rw [jacobiSym.mul_left,jacobiSym.sq_one' h,one_mul]

/-- Composite chart contributions multiply when the modulus is split. -/
theorem split_chart (u : ℤ) (a b : ℕ) (ha : a≠0) (hb : b≠0) :
    jacobiSym u (a*b)=jacobiSym u a*jacobiSym u b :=
  jacobiSym.mul_right' u ha hb

theorem combine_markers (u gd rho : ℤ) (m : ℕ) :
    jacobiSym (u*(gd*rho)) m =
      jacobiSym u m * (jacobiSym gd m * jacobiSym rho m) := by
  rw [jacobiSym.mul_left,jacobiSym.mul_left]

end Yamamura.Research.GlobalTamePairJacobi

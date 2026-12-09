module

public import Mathlib

@[expose] public section

/-! Elementary sign bookkeeping for the candidate nonreal-zero screen.
The analytic explicit formula, zero count, and density estimates are
not formalized here. -/

namespace Yamamura.Research.NonrealZeroScreen

/-- Nonnegative real-zero terms cannot provide a positive prime signal
in the explicit formula, even if a real zero is close to one. -/
public theorem positive_signal_requires_nonreal
    (signal realZeros nonrealZeros error bound : ℝ)
    (hformula : signal = -realZeros - nonrealZeros + error)
    (hreal : 0 ≤ realZeros)
    (herror : error ≤ bound)
    (hsignal : bound < signal) :
    nonrealZeros < 0 := by
  linarith

/-- If low and high nonreal-zero contributions and the residual error
are too small, a large positive signal is impossible. This is a
conditional algebraic lemma, not an assertion about Dirichlet zeros. -/
public theorem positive_signal_excludes_small_contributions
    (signal realZeros lowZeros highZeros error lowBound highBound errorBound : ℝ)
    (hformula : signal = -realZeros - lowZeros - highZeros + error)
    (hreal : 0 ≤ realZeros)
    (hlow : -lowZeros ≤ lowBound)
    (hhigh : -highZeros ≤ highBound)
    (herror : error ≤ errorBound)
    (hsignal : lowBound + highBound + errorBound < signal) :
    False := by
  linarith

end Yamamura.Research.NonrealZeroScreen

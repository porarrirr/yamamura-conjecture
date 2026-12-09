module

namespace Yamamura.Research.TopBandReciprocal

public section

/-- Modular negation of a coefficient list. -/
def negMod (p : Nat) (xs : List Nat) : List Nat :=
  xs.map fun x => (p - x % p) % p

/-- Exact highest-band coefficient controls in constant-first order. -/
def topCoeff3 : List Nat := [2, 1]
def topCoeff5 : List Nat := [4, 2, 3, 1]
def topCoeff7 : List Nat := [6, 3, 2, 5, 4, 1]

theorem top_coefficients_are_negated_reversals :
    negMod 3 topCoeff3.reverse = topCoeff3 ∧
    negMod 5 topCoeff5.reverse = topCoeff5 ∧
    negMod 7 topCoeff7.reverse = topCoeff7 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact monic reciprocal quotients after division by `X-1`. -/
def quotientCoeff3 : List Nat := [1]
def quotientCoeff5 : List Nat := [1, 4, 1]
def quotientCoeff7 : List Nat := [1, 5, 3, 5, 1]

theorem quotient_coefficients_are_reciprocal :
    quotientCoeff3.reverse = quotientCoeff3 ∧
    quotientCoeff5.reverse = quotientCoeff5 ∧
    quotientCoeff7.reverse = quotientCoeff7 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Right side of the modular trace-resultant identity. -/
def traceIdentityValue (p n smaller : Nat) : Nat :=
  n * smaller ^ 2 % p

/-- Predicate comparing an independently computed full Euclidean-resultant
output with the half-degree trace output. -/
def traceIdentityHolds (p n full smaller : Nat) : Prop :=
  full = traceIdentityValue p n smaller

/-- Exact Euclidean-resultant output controls independently replayed in the
standard-library checker. -/
theorem trace_resultant_controls_p3 :
    traceIdentityHolds 3 3 0 1 ∧
    traceIdentityHolds 3 5 2 1 ∧
    traceIdentityHolds 3 7 1 1 ∧
    traceIdentityHolds 3 9 0 1 ∧
    traceIdentityHolds 3 11 2 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem trace_resultant_controls_p5 :
    traceIdentityHolds 5 3 2 3 ∧
    traceIdentityHolds 5 5 0 1 ∧
    traceIdentityHolds 5 7 2 1 ∧
    traceIdentityHolds 5 9 1 3 ∧
    traceIdentityHolds 5 11 1 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem trace_resultant_controls_p7 :
    traceIdentityHolds 7 3 6 4 ∧
    traceIdentityHolds 7 5 5 1 ∧
    traceIdentityHolds 7 7 0 1 ∧
    traceIdentityHolds 7 9 4 4 ∧
    traceIdentityHolds 7 11 4 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem trace_resultant_controls_p11 :
    traceIdentityHolds 11 3 0 0 ∧
    traceIdentityHolds 11 5 9 9 ∧
    traceIdentityHolds 11 7 10 6 ∧
    traceIdentityHolds 11 9 0 0 ∧
    traceIdentityHolds 11 11 0 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Arithmetic form of the local sign obstruction: when `n = 4k+1`, the sign
term `(-1)^((n-1)/2)` is positive. -/
def signExponentPositive (k : Nat) : Nat := (4 * k + 1 - 1) / 2

theorem sign_exponent_positive_even (k : Nat) :
    signExponentPositive k % 2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [signExponentPositive]
      omega

end

end Yamamura.Research.TopBandReciprocal

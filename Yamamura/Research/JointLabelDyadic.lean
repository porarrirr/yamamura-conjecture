module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Basic

/-!
# Repeated-mode identities and the conductor-127 dyadic words

The exact reciprocity and Kummer interpretation are in the
accompanying strategy. These checks concern the core algebra
and two actual finite local correlation calculations.
-/

public section

namespace Yamamura.JointLabelDyadic

section
variable {R : Type*} [CommRing R] [CharP R 2]

theorem degree_eighteen_repeated (x : R) :
    x^18 - 1 = (x^9 - 1)^2 := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  calc
    x^18 - 1 = (x^9-1)^2 + 2*(x^9-1) := by ring
    _ = _ := by simp [h2]

theorem faithful_factor_squared (x : R) :
    (x^6+x^3+1)^2 = x^12+x^6+1 := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  calc
    (x^6+x^3+1)^2 = x^12+x^6+1+2*(x^9+x^6+x^3) := by ring
    _ = _ := by simp [h2]

/-- Two duplicated (orientation-invariant) words have zero product
in the joint cyclic quotient, via the nilpotent orientation factor. -/
theorem duplicate_factor_product (x a b : R) (h : x^18=1) :
    ((1+x^9)*a) * ((1+x^9)*b) = 0 := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  calc
    ((1+x^9)*a) * ((1+x^9)*b) = (1+2*x^9+x^18)*(a*b) := by ring
    _ = 0 := by simp [h2,h,one_add_one_eq_two]

end

def correlate (a t : List ℕ) (g : ℕ) : ℕ :=
  (List.range 18).foldl (fun v j => v + t[j]! * a[(j+g)%18]!) 0

def word (a r u v : List ℕ) : List ℕ :=
  (List.range 18).map fun g => (correlate a v g + correlate r u g) % 2

def alphaSign : List ℕ := [1,1,0,0,1,0,1,1,0,1,1,0,0,1,0,1,1,0]
def alphaUnram : List ℕ := [1,0,1,1,1,0,1,0,1,1,1,1,0,0,1,1,1,0]
def gammaVal : List ℕ := [0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0]
def gammaSign : List ℕ := [0,1,1,1,1,1,1,1,0,0,0,1,1,0,0,0,1,0]
def realUnitSign : List ℕ := [0,1,0,1,1,1,1,0,0]

theorem actual_gamma_word :
    word gammaVal gammaSign alphaSign alphaUnram =
      [1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,1] := by decide

theorem actual_unit_word_zero :
    word (List.replicate 18 0) (realUnitSign ++ realUnitSign) alphaSign alphaUnram =
      List.replicate 18 0 := by decide

/-- Add the conjugate by the inverse of the extra prime 5, whose
class in the joint field is 3 (modulo 18). -/
def addShiftThree (a : List ℕ) : List ℕ :=
  (List.range 18).map fun j => (a[j]! + a[(j+3)%18]!) % 2

theorem actual_mixed_gamma_word :
    word gammaVal gammaSign (addShiftThree alphaSign) (addShiftThree alphaUnram) =
      [0,0,1,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1] := by decide

theorem actual_mixed_unit_word_zero :
    word (List.replicate 18 0) (realUnitSign ++ realUnitSign)
      (addShiftThree alphaSign) (addShiftThree alphaUnram) =
      List.replicate 18 0 := by decide

/-- The extra period at the two surviving 3-power levels. -/
def threeCorrection : List ℕ := [1,1,0,1,0,0,0,0,1,0,0,0,1,1,0,1,1,1]

def addShiftInverseOne (a : List ℕ) : List ℕ :=
  (List.range 18).map fun j => (a[j]! + a[(j+17)%18]!) % 2

theorem actual_three_gamma_word :
    word gammaVal gammaSign (addShiftInverseOne alphaSign)
      (addShiftInverseOne (List.zipWith (fun a b => (a+b)%2) alphaUnram threeCorrection)) =
      [0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,0,1] := by decide

end Yamamura.JointLabelDyadic

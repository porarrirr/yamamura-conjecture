module

public import Mathlib.Data.List.Basic

public section

namespace Yamamura.Research.PackedQ3Deeper

/-- (Dyadic index, first odd root, last odd root, number of roots). -/
def blocks : List (Nat × Nat × Nat × Nat) :=
  [(69,29756406295,32140592217,1192092962),
   (70,42081913349,45453661417,1685874035),
   (71,59512812589,64281184435,2384185924),
   (72,84163826699,90907322833,3371748068),
   (73,119025625177,128562368871,4768371848)]

/-- Endpoint inequalities include the immediately adjacent odd roots. -/
theorem endpointArithmetic :
    (blocks.all fun (k,a,b,n) => decide (
      a % 2 = 1 ∧ b % 2 = 1 ∧
      2*(a-2)^2 < 3*2^k ∧ 3*2^k ≤ 2*a^2 ∧
      4*b^2 < 7*2^k ∧ 7*2^k ≤ 4*(b+2)^2 ∧ a+2*(n-1)=b)) = true := by
  decide

theorem exactFiniteCount :
    (blocks.map fun (_,_,_,n) => n).sum = 13402272837 := by
  decide

/-- A binary row span of dimension at most one cannot detect all three
nonzero functionals. The masks used by the external checker supply these
tests respectively for the lower packet, full product and their sum. -/
theorem threeTestsExcludeOneLine (x y : Bool) :
    ¬ (x = true ∧ y = true ∧ xor x y = true) := by
  cases x <;> cases y <;> decide

end Yamamura.Research.PackedQ3Deeper

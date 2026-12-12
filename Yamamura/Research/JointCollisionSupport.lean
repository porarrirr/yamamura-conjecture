import Mathlib.Tactic.Ring

namespace Yamamura.Research.JointCollisionSupport

/-- The colength generators of an ideal are unchanged after adding a multiple
of the first generator's rational norm to the second. This identity certifies
that the multiple lies in the principal ideal, in the basis 1, omega. -/
theorem norm_multiple_in_ideal (m a b c d : ℤ) :
    let N := a * (a + b) - m * b^2
    let u := (a+b)*c - m*b*d
    let v := a*d-b*c
    (a*u + m*b*v, b*u+(a+b)*v) = (N*c,N*d) := by
  dsimp
  congr 1 <;> ring

/-- Contents of the direct and reflected products, expressed by the exponents
a,b and c,d at the two primes in a split quadratic field. -/
theorem content_parity (a b c d : ℤ)
    (hsquare : (a+b+c+d) % 2 = 0) :
    (min (a+c) (b+d) + min (b+c) (a+d)) % 2 = (a+b) % 2 := by
  simp only [min_def]
  split <;> split <;> omega

/-- The two difference-two defects have opposite parity membership exactly
at shared odd rational valuations, under the common even-total hypothesis. -/
theorem defect_xor (a b c d : ℤ)
    (hsquare : (a+b+c+d) % 2 = 0) :
    (((a-b)+(c-d)) % 4 = 2 ↔
      ¬ (((c-d)-(a-b)) % 4 = 2)) ↔ (a+b) % 2 = 1 := by
  omega

/-- Two opposite-label depth-one contacts cannot contribute the difference-two
defect of the direct product; same-label ones cannot contribute its content. -/
theorem depth_one_cross :
    min (1+1 : ℤ) (0+0) = 0 ∧
    min (0+1 : ℤ) (1+0) = 1 ∧
    min (1+0 : ℤ) (0+1) = 1 ∧
    min (0+0 : ℤ) (1+1) = 0 := by decide

end Yamamura.Research.JointCollisionSupport

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

public section

namespace Yamamura.Research.LowerPacketPrimitive

def A (q : ℤ) := 3*q^4-3*q^3+7*q^2-5*q+2
def B (q : ℤ) := 15*q^5-55*q^4+65*q^3-97*q^2+60*q-12

theorem bezout (q : ℤ) :
    (4485*q^4-38555*q^3+82145*q^2-53233*q+72998)*A q +
    (-897*q^3+5319*q^2-2843*q+7289)*B q = 58528 := by
  unfold A B
  ring

theorem commonDivisor (p q : ℤ) (hA : p ∣ A q) (hB : p ∣ B q) :
    p ∣ (58528 : ℤ) := by
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hB
  refine ⟨(4485*q^4-38555*q^3+82145*q^2-53233*q+72998)*x +
      (-897*q^3+5319*q^2-2843*q+7289)*y, ?_⟩
  rw [← bezout q, hx, hy]
  ring

def e1 (s : ℚ) := s*(s-1)/2
def e2 (s : ℚ) := s*(s-2)*(s-1)*(3*s-1)/24
def e3 (s : ℚ) := s^2*(s-3)*(s-2)*(s-1)^2/48
def e4 (s : ℚ) := s*(s-4)*(s-3)*(s-2)*(s-1)*(15*s^3-30*s^2+5*s+2)/5760

def z2 (s : ℚ) := -(s^2)*e2 s + e2 s - (s+1)*(e1 s)^2
def z3 (s : ℚ) := -(s^3)*e3 s - e3 s + (s+1)*e1 s*e2 s
def z4 (s : ℚ) := -(s^4)*e4 s + e4 s - (s+1)*e1 s*e3 s

def w2 (s : ℚ) := ((s-1)*s+s)*e1 s
def w3 (s : ℚ) := ((s-2)*s^2-s)*e2 s
def w4 (s : ℚ) := ((s-3)*s^3+s)*e3 s

theorem thirdDeterminant (s : ℚ) :
    576*(z3 s*w2 s-w3 s*z2 s) =
      s^3*(s-2)*(s-1)^3*(s+1)^2*(3*s^4-3*s^3+7*s^2-5*s+2) := by
  unfold z3 z2 w3 w2 e1 e2 e3
  ring

theorem fourthDeterminant (s : ℚ) :
    11520*(z4 s*w2 s-w4 s*z2 s) =
      s^4*(s-3)*(s-2)*(s-1)^3*(s+1)^2*
        (15*s^5-55*s^4+65*s^3-97*s^2+60*s-12) := by
  unfold z4 z2 w4 w2 e1 e2 e3 e4
  ring

/-- Above the degree the complementary root packet cannot all be double. -/
theorem complementTooLarge (s : ℤ) (hs : 3 ≤ s) :
    s^2 < 2*(s^2-s) := by
  nlinarith [mul_pos (show 0 < s by omega) (show 0 < s-2 by omega)]

end Yamamura.Research.LowerPacketPrimitive

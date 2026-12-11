module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.Push

public section

namespace Yamamura.Research.GaussianPacketRankGap

/-- The forced first row is (A,J)=(1,0); a second row with J=1 is independent. -/
theorem witnessRowsIndependent (a : Bool) :
    (true, false) ≠ (a, true) ∧ (a, true) ≠ (false, false) := by
  cases a <;> decide

/-- Two nonempty, different odd-support sets can use distinct primes. -/
theorem distinctSupport {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    (hA : A.Nonempty) (hB : B.Nonempty) (hne : A ≠ B) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hab : a = b := h a ha b hb
  subst b
  apply hne
  ext x
  constructor
  · intro hx
    have he := h x hx a hb
    simpa only [he] using hb
  · intro hx
    have he := h a ha x hx
    simpa only [he] using ha

theorem movingAnchorArithmetic :
    (21040977633 : Nat)%53 = 52 ∧ (21040977633 : Nat)%6 = 3 ∧
    (21040977633 : Nat)^2/107^10 = 2 ∧ (21040977633 : Nat)^2/179^9 = 2 ∧
    21040956675 ≤ (21040977633 : Nat) ∧ (21040977633 : Nat) ≤ 21040956675+25440 ∧
    25440 < 6*53*89 := by
  decide

end Yamamura.Research.GaussianPacketRankGap

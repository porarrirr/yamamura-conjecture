module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.SingleLeftoverHasse

/-- Evaluate the geometric polynomial after removing all but one
of the harmonic digit roots. -/
theorem leftover_numerator {K : Type*} [CommRing K] (b γ g w : K) (n : ℕ)
    (hγ : γ ^ n = -(b ^ n))
    (h : (γ-1)*g*w = γ^n-1) :
    (1-γ)*g*w = b^n+1 := by
  linear_combination -h-hγ

/-- The reciprocal stripped value of the first Hasse numerator differs
by a square factor from the harmonic value-at-one formula. -/
theorem first_representative {K : Type*} [Field K]
    (b γ h1 dh g1 gg w N : K) (hb : b ≠ 0)
    (hadj : (1-γ)*g1=b*h1) (hder : b*dh=gg)
    (hval : (1-γ)*gg*w=N) :
    (1-γ)^2*dh*g1*w=h1*N := by
  apply mul_left_cancel₀ hb
  calc
    b * ((1-γ)^2*dh*g1*w) = ((1-γ)*g1)*((1-γ)*(b*dh)*w) := by ring
    _ = b*(h1*N) := by rw [hadj,hder,hval]; ring

def ch (p : ℕ) (a : ℤ) : ℤ :=
  if (a^((p-1)/2)) % (p:ℤ) = 1 then 1 else -1

theorem band_four_anchor_characters :
    Nat.Prime 811 ∧
    ch 811 542 = -1 ∧ ch 811 276 = 1 ∧ ch 811 308 = 1 ∧
    ch 7 3 = -1 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

end Yamamura.Research.SingleLeftoverHasse

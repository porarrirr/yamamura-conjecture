module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer bounds for two nonsplit upper orbits

The cyclotomic, harmonic and small-cofactor premises are accounted for
in the companion strategy note; this file proves the arithmetic implications.
-/

public section
namespace Yamamura.Research.CompanionStride

/-- In the critical exponent case, `P = p-1` and `C = Φ_f(p)/q²`.
The hypothesis uses the stronger cofactor floor after the mod-3 test. -/
theorem critical_exponent {P f C : ℕ} (hf : 5 ≤ f)
    (hc : 6*f+1 ≤ C) (hband : (2*f+2)*C < (P+1)^2+(P+1)+2) :
    12*f^2 < P^2 ∧ 81*f^2 < 4*(P*C) := by
  have h := (Nat.mul_le_mul_left (2*f+2) hc).trans_lt hband
  have hs : 12*f^2 < P^2 := by
    by_cases hh : P ≤ 4*f
    · nlinarith
    · nlinarith [Nat.pow_le_pow_left (show 4*f ≤ P by omega) 2]
  have ht : 27*f < 8*P := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith
  exact ⟨hs, by
    nlinarith [Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < f),
      Nat.mul_le_mul_left P hc]⟩

/-- The lower bands for `a ≤ f-4` have a cubic cost already. -/
theorem cubic_cost {p f K : ℕ} (hf : 3 ≤ f) (hp : 2*f+3 ≤ p)
    (hc : p^3 ≤ K) : p^2 < K ∧ 81*f^2 < 4*K := by
  have h0 := Nat.pow_le_pow_left (show 2*f ≤ p by omega) 2
  have h1 := Nat.mul_le_mul_right (p^2) (show 9 ≤ p by omega)
  constructor <;> nlinarith [Nat.pow_le_pow_left (show 3 ≤ f by omega) 2]

/-- At exponent `a = f-2`, the cubic bound leaves only small indices
for a separate integer check. -/
theorem short_exponent {P f C : ℕ} (hf : 3 ≤ f) (hc : f ≤ C)
    (hb : (2*f+2)*C ≤ P+2) (hsmall : P*C ≤ (9*(f-1))^2) : f ≤ 40 := by
  have h := (Nat.mul_le_mul_left (2*f+2) hc).trans hb
  have h0 := Nat.mul_le_mul_right f h
  have h1 := Nat.mul_le_mul_left P hc
  have h2 := Nat.pow_le_pow_left (show 9*(f-1) ≤ 9*f by omega) 2
  by_contra! hlarge
  have h3 := Nat.mul_le_mul_right (f^2) (show 41 ≤ f by omega)
  nlinarith [Nat.mul_le_mul_left f hf]

/-- Either the residue-field base is small relative to the cost, or
the saturated exponent has a stronger cost. No real powers needed. -/
theorem growing_stride {p f K n B : ℕ}
    (hcase : (p^2 < K ∧ 81*f^2 < 4*K ∧ n < p^f) ∨
      (p < K ∧ (9*(f-1))^2 < K ∧ n < p^(f-1)))
    (hB : B^(2*B) ≤ n^9) : B^2 < K := by
  by_contra! h
  rcases hcase with ⟨hs,hcost,hn⟩ | ⟨hs,hcost,hn⟩
  · have hpb := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hs.trans_le h)
    have hfb : 9*f < 2*B := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      nlinarith
    have h1 : n^9 < B^(f*9) := by
      rw [Nat.pow_mul]
      exact Nat.pow_lt_pow_left (hn.trans_le (Nat.pow_le_pow_left hpb.le f)) (by decide)
    exact (Nat.not_lt_of_le hB) (h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  · have hfb := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (hcost.trans_le h)
    have hpb := hs.le.trans h
    have h1 : n^9 < B^(2*(f-1)*9) := by
      rw [Nat.pow_mul B _ 9, Nat.pow_mul B 2 (f-1)]
      exact Nat.pow_lt_pow_left
        (hn.trans_le (Nat.pow_le_pow_left hpb (f-1))) (by decide)
    exact (Nat.not_lt_of_le hB) (h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

end Yamamura.Research.CompanionStride


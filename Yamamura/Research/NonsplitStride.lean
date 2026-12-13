module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace Yamamura.Research.NonsplitStride

/-! # A growing cost floor for nonsplit common support

The arithmetic input in the second branch comes from the prime-order
cyclotomic cofactor and the leading harmonic band. See the accompanying
argument for why a common odd-order nonsplit contact supplies the inputs.
No existence or noncancellation of a contact is assumed in this calculation.
-/

/-- If `C = Φ_f(p)/n ≥ f` and the leading band forces
`(2f+2)C ≤ p+1`, the cost `K = (p-1)C` pays for the exponent.
Here `P = p-1`. -/
theorem small_stride_cost {P f C : ℕ} (hf : 3 ≤ f) (hc : f ≤ C)
    (hband : (2 * f + 2) * C ≤ P + 2) :
    (4 * (f - 1)) ^ 2 < P * C ∧ P + 1 < P * C := by
  have hb := (Nat.mul_le_mul_left (2*f + 2) hc).trans hband
  have hpoly : (4 * (f - 1)) ^ 2 + 2*f < (2*f+2)*f*f := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hf
    rw [show 3+d-1 = d+2 by omega]
    nlinarith [Nat.zero_le (d^3), Nat.zero_le (d^2)]
  constructor
  · have h := hpoly.trans_le (Nat.mul_le_mul_right f hb)
    rw [Nat.add_mul] at h
    exact (Nat.lt_of_add_lt_add_right h).trans_le (Nat.mul_le_mul_left P hc)
  · have hP : 2 ≤ P := by nlinarith
    have h := Nat.mul_le_mul_left P (show 3 ≤ C by omega)
    omega

/-- Integer cutoff: `B^B ≤ n²` forces `K > B²` in either of
the nonsplit cases. This avoids evaluating any logarithm or real power. -/
theorem nonsplit_stride {p f K n B : ℕ} (hf : 3 ≤ f) (hp : 2*f+3 ≤ p)
    (hn : n < p^f)
    (hcase : p^2 < K ∨ (∃ C : ℕ, f ≤ C ∧ (2*f+2)*C ≤ p+1 ∧
      K = (p-1)*C ∧ n < p^(f-1)))
    (hB : B^B ≤ n^2) : B^2 < K := by
  by_contra! h
  rcases hcase with hlarge | ⟨C, hc, hband, hk, hsmall⟩
  · have hpb := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (hlarge.trans_le h)
    have h1 : n^2 < B^(f*2) := by
      rw [Nat.pow_mul]
      exact Nat.pow_lt_pow_left (hn.trans_le (Nat.pow_le_pow_left hpb.le f)) (by decide)
    exact (Nat.not_lt_of_le hB) (h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  · obtain ⟨hcost, hbase⟩ := small_stride_cost (P := p-1) hf hc (by omega)
    rw [← hk] at hcost hbase
    have hfb := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (hcost.trans_le h)
    have hpb : p ≤ B^2 := by omega
    have h1 : n^2 < B^(2*(f-1)*2) := by
      rw [Nat.pow_mul B _ 2, Nat.pow_mul B 2 (f-1)]
      exact Nat.pow_lt_pow_left
        (hsmall.trans_le (Nat.pow_le_pow_left hpb (f-1))) (by decide)
    exact (Nat.not_lt_of_le hB) (h1.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The current residual prefix permits the uniform choice `B = 19`. -/
theorem residual_cutoff {q : ℕ} (hq : 1284239 ≤ q) :
    19^19 ≤ (q^2)^2 := by
  exact (show 19^19 ≤ ((1284239 : ℕ)^2)^2 by decide).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq 2) 2)

/-- Convert the stride bound into the residue-field size bound on the
whole residual range, without taking real powers or logarithms. -/
theorem residual_field_size {q p f K : ℕ} (hq : 1284239 ≤ q)
    (hf : 3 ≤ f) (hp : 2*f+3 ≤ p) (hn : q^2 < p^f)
    (hcase : p^2 < K ∨ (∃ C : ℕ, f ≤ C ∧ (2*f+2)*C ≤ p+1 ∧
      K = (p-1)*C ∧ q^2 < p^(f-1)))
    (hK : K * q^2 + 1 = p^f) : 361 * q^2 + 1 < p^f := by
  have h := nonsplit_stride hf hp hn hcase (residual_cutoff hq)
  rw [← hK]
  exact Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_right h (by positivity)) 1

/--If every prime factor has cleared the split floor, the entire
cheap overlap must itself be a prime. The split-floor hypothesis comes
from the separate number-theoretic argument and the finite sieve. -/
theorem cheap_overlap_prime {D n : ℕ} (hn : 10000000 ≤ n)
    (hd : 1 < D) (hcheap : D ≤ 10000000 * n + 1)
    (hmin : ∀ p : ℕ, p.Prime → p ∣ D → n < p) : D.Prime := by
  have hp := Nat.minFac_prime (by omega : D ≠ 1)
  have hpD := Nat.minFac_dvd D
  have hlarge := hmin _ hp hpD
  by_contra hcomposite
  have hcost := Nat.minFac_sq_le_self (by omega : 0 < D) hcomposite
  have h1 : (n+1)^2 ≤ D := (Nat.pow_le_pow_left hlarge 2).trans hcost
  nlinarith [Nat.mul_le_mul_right n hn]

end Yamamura.Research.NonsplitStride



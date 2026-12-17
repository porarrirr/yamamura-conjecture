module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Products of geometric second-band tests with a common variable

The four multipliers are taken in the algebraic closure, with 1 at the
first corner. A primitive root isolates one binomial even if some of
the other binomials have common zeros. -/

@[expose] public section
namespace Yamamura.Research.ScaledDivisorSigns

open Polynomial Finset

variable {K : Type*} [Field K]

private theorem unique_zero {ι : Type*} [DecidableEq ι] (F : ι → K[X])
    {T : Finset ι} {i : ι} (hi : i ∈ T) {z : K}
    (hzero : (F i).eval z = 0) (hd : (derivative (F i)).eval z ≠ 0)
    (hrest : ∀ k ∈ T, (F k).eval z = 0 → k = i) :
    ∀ (c : K) (Q : K[X]), (∏ k ∈ T, F k) ≠ C c * Q ^ 2 := by
  let R := ∏ k ∈ T.erase i, F k
  have hr : R.eval z ≠ 0 := by
    unfold R
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro k hk he
    exact (mem_erase.mp hk).1 (hrest k (mem_erase.mp hk).2 he)
  intro c Q h
  rw [← mul_prod_erase T F hi] at h
  change F i * R = C c * Q ^ 2 at h
  have hval := congrArg (eval z) h
  simp only [eval_mul, eval_C, eval_pow, hzero, zero_mul] at hval
  have hder := congrArg (fun P : K[X] => (derivative P).eval z) h
  simp only [derivative_mul, derivative_C, derivative_pow, eval_add, eval_mul,
    eval_C, eval_pow, hzero, zero_mul, zero_add, add_zero] at hder
  apply mul_ne_zero hd hr
  rw [hder]
  rcases mul_eq_zero.mp hval.symm with hc | hq
  · rw [hc, zero_mul]
  · simp [eq_zero_of_pow_eq_zero hq]

/-- The exact pullback in the four-corner estimate. The field element
`a` comes from the frozen part of the exponent, and `J` is the subgroup index. -/
noncomputable def pullback (B : Finset ℕ) (W : Finset K) (a : K) (J : ℕ) : K[X] :=
  ∏ bw ∈ B ×ˢ W, (C ((a * bw.2) ^ bw.1) * X ^ (J * bw.1) + 1)

/-- No bound on the number of repeated zeros away from the selected
corner is needed. In the application, each nonidentity multiplier has
a prime factor in its order greater than both 2 and the largest slope. -/
theorem nonsquare [IsAlgClosed K] {B : Finset ℕ} {W : Finset K}
    {a : K} {J M : ℕ} (hM : M ∈ B) (hpos : ∀ b ∈ B, 0 < b)
    (hmax : ∀ b ∈ B, b ≤ M) (h1 : 1 ∈ W)
    (hsep : ∀ w ∈ W, w ≠ 1 → ∀ b ∈ B, w ^ (b * (2 * M)) ≠ 1)
    (ha : a ≠ 0) (hJ : 0 < J) (hc : ((2 * M : ℕ) : K) ≠ 0)
    (hjc : ((J * M : ℕ) : K) ≠ 0) :
    ∀ (c : K) (Q : K[X]), pullback B W a J ≠ C c * Q ^ 2 := by
  classical
  have hm := hpos M hM
  let : NeZero ((2 * M : ℕ) : K) := ⟨hc⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (2 * M)
  have hzn : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hneg : ζ ^ M = -1 := by
    apply (sq_eq_one_iff.mp (show (ζ ^ M) ^ 2 = 1 by
      rw [← pow_mul, Nat.mul_comm]
      exact hζ.pow_eq_one)).resolve_left
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ / a) hJ
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow hJ.ne'] at hz
    exact div_ne_zero hzn ha hz.symm
  let F := fun bw : ℕ × K => C ((a * bw.2) ^ bw.1) * X ^ (J * bw.1) + 1
  have hv (b : ℕ) (w : K) : (F (b,w)).eval z = (w * ζ)^b + 1 := by
    simp only [F, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one,
      pow_mul z J b, hz, ← mul_pow]
    rw [mul_comm a w, mul_assoc, mul_div_cancel₀ _ ha]
  apply unique_zero F (T := B ×ˢ W) (i := (M,1)) (mem_product.mpr ⟨hM, h1⟩) (z := z)
  · rw [hv, one_mul, hneg, neg_add_cancel]
  · simp only [F, derivative_add, derivative_C_mul_X_pow, derivative_one,
      add_zero, eval_mul, eval_C, eval_pow, eval_X, mul_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hjc) (pow_ne_zero _ hz0)
  rintro ⟨b,w⟩ hbw he
  obtain ⟨hb, hw⟩ := mem_product.mp hbw
  rw [hv] at he
  have heq := eq_neg_of_add_eq_zero_left he
  have he2 : (w * ζ) ^ (2 * b) = 1 := by
    rw [Nat.mul_comm, pow_mul, heq, neg_sq, one_pow]
  by_cases hw1 : w = 1
  · subst w
    rw [one_mul] at he2
    have := hmax b hb
    have := hpos b hb
    have hbm : b = M := by
      by_contra hne
      exact hζ.pow_ne_one_of_pos_of_lt (by omega : 2 * b ≠ 0) (by omega) he2
    rw [hbm]
  exfalso
  apply hsep w hw hw1 b hb
  have hpow : (w * ζ) ^ (b * (2 * M)) = 1 := by
    rw [show b * (2 * M) = 2 * b * M by ring, pow_mul, he2, one_pow]
  rw [mul_pow, pow_mul' ζ, hζ.pow_eq_one, one_pow, mul_one] at hpow
  exact hpow

end Yamamura.Research.ScaledDivisorSigns

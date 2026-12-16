module

public import Yamamura.Research.OddSquareCriterion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.OrderOfElement

/-! # Signed roots of two and a rational exponent in the second band

At an odd square n, a relation B n ≡ A modulo d can be used on a
d-th root of unity z with s z^B = 2 and s² = 1. Only the exponent
on z is divided. This also works for even denominators.
-/

@[expose] public section
namespace Yamamura.Research.RationalSquarePeriod

open Finset OddSquare

/-- A local certificate whose sign is tested before m is specified. -/
def Seed (p A B d : ℕ) : Prop :=
  ∃ s z : ZMod p, s^2 = 1 ∧ s * z^B = 2 ∧ z^d = 1 ∧
    ¬ IsSquare (3 * (s * z^A + 1))

theorem evaluate {p n A B d : ℕ} {s z : ZMod p} (hn : Odd n)
    (hs : s^2 = 1) (hb : s * z^B = 2) (hd : z^d = 1)
    (hc : B*n ≡ A [MOD d]) : (2 : ZMod p)^n = s * z^A := by
  have he : s^n = s := by
    obtain ⟨k, hk⟩ := hn
    rw [hk, pow_add, pow_mul, hs, one_pow, one_mul, pow_one]
  rw [← hb, mul_pow, he, ← pow_mul, pow_eq_pow_of_modEq hc hd]

/-- Only the congruence and the location of the prime depend on m. -/
theorem Seed.detects {m p A B d : ℕ} (h : Seed p A B d)
    (ho : m % 2 = 1) (hp : p.Prime) (h5 : 5 ≤ p)
    (he : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hc : B*m^2 ≡ A [MOD d]) : Detects m p := by
  obtain ⟨s,z,hs,hb,hd,hns⟩ := h
  refine ⟨hp, h5, he, ?_⟩
  rw [evaluate (Nat.odd_iff.mpr ho).pow hs hb hd hc]
  exact hns

/-- Bad primes in a squarefree period cover all failed tests. The weights
of the successful tests are bounded above by one each. -/
theorem detection_bound {m A B : ℕ} (ho : m % 2 = 1) (ha : A ≤ B*m^2)
    (P Q : Finset ℕ) (d : ℕ → ℕ) (w cost : ℕ → ℝ)
    (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hs : ∀ p ∈ P, Seed p A B (d p))
    (hd : ∀ p ∈ P, Squarefree (d p) ∧ (d p).primeFactors ⊆ Q)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1)
    (hc : ∀ q ∈ Q, (∑ p ∈ P, if q ∈ (d p).primeFactors then w p else 0) ≤ cost q) :
    ∃ T ⊆ P, (∀ p ∈ T, Detects m p) ∧
      (∑ p ∈ P, w p) ≤ (T.card : ℝ) + ∑ q ∈ Q.filter (fun q => ¬ q ∣ B*m^2 - A), cost q := by
  let E := Q.filter (fun q => ¬ q ∣ B*m^2 - A)
  let T := P.filter (fun p => d p ∣ B*m^2 - A)
  refine ⟨T, filter_subset _ _, ?_, ?_⟩
  · intro p h
    obtain ⟨hm, ht⟩ := mem_filter.mp h
    exact (hs p hm).detects ho (hp p hm).1 (hp p hm).2.1 (hp p hm).2.2
      ((Nat.modEq_iff_dvd' ha).mpr ht).symm
  have hrow (p : ℕ) (h : p ∈ P) :
      w p ≤ (if d p ∣ B*m^2 - A then 1 else 0) +
        ∑ q ∈ E, if q ∈ (d p).primeFactors then w p else 0 := by
    split
    · exact (hw p h).2.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => by
        split <;> simp [(hw p h).1]))
    next hbad =>
      rw [zero_add]
      have hmiss : ∃ q ∈ (d p).primeFactors, ¬ q ∣ B*m^2 - A := by
        by_contra! hall
        have hn : B*m^2 - A ≠ 0 := by
          intro hz
          exact hbad (hz.symm ▸ dvd_zero _)
        have hsub : (d p).primeFactors ⊆ (B*m^2 - A).primeFactors :=
          fun q hq => Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hq, hall q hq, hn⟩
        apply hbad
        simpa only [Nat.prod_primeFactors_of_squarefree (hd p h).1] using
          (Nat.prod_primeFactors_dvd_iff hn).mpr hsub
      obtain ⟨q,hq,hno⟩ := hmiss
      have he : q ∈ E := mem_filter.mpr ⟨(hd p h).2 hq, hno⟩
      calc
        w p = (if q ∈ (d p).primeFactors then w p else 0) := (ite_eq_left hq).symm
        _ ≤ _ := single_le_sum (f := fun r => if r ∈ (d p).primeFactors then w p else 0)
          (fun _ _ => by split <;> simp [(hw p h).1]) he
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, sum_comm]
  exact add_le_add le_rfl (sum_le_sum fun q hq => hc q (mem_filter.mp hq).1)

/-- Along this progression the exponent on z is constant, even though
the root changes additively as well as multiplicatively. -/
def root (p b c x k : ℕ) : ℕ := (c*p^(2*k+1) + x) / b

def Solves (m : ℕ) : Prop :=
  ¬ IsSquare (truncatedLog (m^2)).discr ∧
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2)))

/-- One seed and two endpoint inequalities suffice for all odd exponents
and all further multiplications of the root by a power of p. -/
theorem progression {p b c x d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hb : 0 < b)
    (hl : 2*b^2 ≤ c^2) (hu : (c*p+x)^2 < 3*(b*p)^2)
    (ho : p^2 ≡ 1 [MOD b*2]) (hx : c*p+x ≡ b [MOD b*2])
    (hd : p ≡ 1 [MOD d]) (hs : Seed p ((c+x)^2) (b^2) d) (k j : ℕ) :
    Solves (root p b c x k * p^j) := by
  let m := root p b c x k
  let t := p^(2*k+1)
  have ht : 0 < t := pow_pos hp.pos _
  have hcon : c*t+x ≡ b [MOD b*2] := by
    have hh : t ≡ p [MOD b*2] := by
      unfold t
      rw [pow_succ, pow_mul]
      simpa only [one_pow, one_mul] using (ho.pow k).mul_right p
    exact (((hh.mul_left c).add_right x).trans hx)
  have hm : b*m = c*t+x :=
    Nat.mul_div_cancel' ((hcon.dvd_iff (dvd_mul_right b 2)).mpr dvd_rfl)
  have hodd : m % 2 = 1 := by
    have hh : m ≡ 1 [MOD 2] := by
      apply Nat.ModEq.mul_left_cancel' hb.ne'
      rw [hm, mul_one]
      exact hcon
    exact hh
  have hband : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e := by
    refine ⟨(2*k+1)*2, by omega, ?_, ?_⟩ <;> rw [pow_mul p (2*k+1)]
    · apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 2)
      calc
        b^2 * (2*t^2) = 2*b^2*t^2 := by ring
        _ ≤ c^2*t^2 := Nat.mul_le_mul_right _ hl
        _ = (c*t)^2 := (mul_pow c t 2).symm
        _ ≤ (c*t+x)^2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
        _ = b^2*m^2 := by rw [← hm, mul_pow]
    · have hpt : p ≤ t := by
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ 2*k+1 by omega)
      have hmul : p*(c*t+x) ≤ (c*p+x)*t := by
        rw [mul_add, add_mul, show p*(c*t) = c*p*t by ring, mul_comm p x]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hpt) _
      apply Nat.lt_of_mul_lt_mul_left (a := (b*p)^2)
      calc
        (b*p)^2*m^2 = (p*(c*t+x))^2 := by rw [← hm]; ring
        _ ≤ ((c*p+x)*t)^2 := Nat.pow_le_pow_left hmul 2
        _ = (c*p+x)^2*t^2 := mul_pow _ _ _
        _ < 3*(b*p)^2*t^2 := Nat.mul_lt_mul_of_pos_right hu (pow_pos ht 2)
        _ = (b*p)^2*(3*t^2) := by ring
  have hper : b^2*m^2 ≡ (c+x)^2 [MOD d] := by
    rw [← mul_pow, hm]
    have h : t ≡ 1 [MOD d] := by simpa only [one_pow] using hd.pow (2*k+1)
    simpa only [mul_one] using ((h.mul_left c).add_right x).pow 2
  exact (hs.detects hodd hp h5 hband hper).tower hodd j

/-- The negative sign matters here. The seed with +77^49 is a square. -/
theorem thirds (k j : ℕ) : Solves (root 83 3 5 2 k * 83^j) := by
  apply progression (d := 41) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨-1,77,by decide,by decide,by decide,?_⟩
  change ¬ ∃ y : ZMod 83, 3 * (-1 * 77^((5+2:ℕ)^2) + 1) = y*y
  decide +kernel

/-- Even denominator. The rational exponent is 324/64 = 81/16. -/
theorem eighths (k j : ℕ) : Solves (root 47 8 13 5 k * 47^j) := by
  apply progression (d := 23) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨1,42,by decide,by decide,by decide,?_⟩
  change ¬ ∃ y : ZMod 47, 3 * (1 * 42^((13+5:ℕ)^2) + 1) = y*y
  decide +kernel

end Yamamura.Research.RationalSquarePeriod

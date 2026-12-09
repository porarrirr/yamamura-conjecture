module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Arithmetic components of the high-conductor mass reduction.
The wild conductor caps and the analytic mass estimates are separate prose proofs. -/

@[expose] public section

namespace Yamamura.HighConductorBlock

/-- Removing the overlap with a complementary factor preserves even exponents
if the product of the two factors is square. -/
theorem quotient_gcd_isSquare (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : IsSquare (x * y)) : IsSquare (x / x.gcd y) := by
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  have h := Nat.isSquare_iff_even_factorization.mp hxy p hp
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply] at h
  rw [Nat.factorization_div (Nat.gcd_dvd_left x y), Nat.factorization_gcd hx hy,
    Finsupp.tsub_apply, Finsupp.inf_apply]
  rcases h with ⟨k, hk⟩
  by_cases hs : x.factorization p ≤ y.factorization p
  · simp [min_eq_left hs]
  · have ht : y.factorization p ≤ x.factorization p := le_of_not_ge hs
    rw [min_eq_right ht]
    refine ⟨k - y.factorization p, ?_⟩
    omega

/-- A larger weighted power moment bounds the mass of a tail.
This finite inequality does not assume probabilistic independence. -/
theorem moment_tail {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w u : ι → K) (D : K) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hD : ∀ i ∈ s, D ≤ u i) :
    D * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * u i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  simpa only [mul_comm D (w i)] using mul_le_mul_of_nonneg_left (hD i hi) (hw i hi)

/-- The geometric identity in the prime-power factors of the supported
totient sum. This is over a ring so it also applies to rational weights. -/
theorem weighted_geometric {R : Type*} [CommRing R] (p : R) (a : ℕ) :
    (p - 1)^2 * (∑ j ∈ Finset.range a, p^j) = (p - 1) * (p^a - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- A local survival-function identity for the truncated prime valuation
moment used in the totient-tail cutoff. -/
theorem survival_moment {R : Type*} [CommRing R] (q w : ℕ → R) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1), (q j - q (j+1)) * w j) + q (a+1) * w a =
    q 0 * w 0 + ∑ j ∈ Finset.range a, q (j+1) * (w (j+1) - w j) := by
  induction a with
  | zero => simp; ring
  | succ a ih =>
      simp only [Finset.sum_range_succ] at ih ⊢
      linear_combination ih

/-- Summing the discrete overlap fibers over a full cyclic period counts all
k^2 pairs of indices, independently of the modulus. -/
theorem pair_fiber_total {T : Type*} [Fintype T] [DecidableEq T] (k : ℕ)
    (f : Fin k × Fin k → T) :
    (∑ t : T, ((Finset.univ : Finset (Fin k × Fin k)).filter fun i => f i = t).card)
        = k^2 := by
  let s : Finset (Fin k × Fin k) := Finset.univ
  have hm : ∀ a ∈ s, f a ∈ (Finset.univ : Finset T) := by simp
  have h := Finset.card_eq_sum_card_fiberwise hm
  simpa [s, pow_two] using h.symm

/-- The integer triangular overlap on a single period has mass k². -/
theorem periodic_weight_single (d k : ℕ) (hk : 2*k ≤ d) :
    (∑ r ∈ Finset.range d, (k - min r (d-r))) = k^2 := by
  let b := d - 2*k
  let f := fun r : ℕ => k - min r (d-r)
  have hdb : d = k + (b+k) := by dsimp [b]; omega
  have hl : ∑ r ∈ Finset.range k, f r = ∑ r ∈ Finset.range k, (k-r) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hkr := Finset.mem_range.mp hr
    dsimp [f]
    rw [min_eq_left (by omega)]
  have hz : ∑ r ∈ Finset.range b, f (k+r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hbr := Finset.mem_range.mp hr
    apply Nat.sub_eq_zero_of_le
    exact le_min (by omega) (by omega)
  have hright : ∑ r ∈ Finset.range k, f (k+(b+r)) = ∑ r ∈ Finset.range k, r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hkr := Finset.mem_range.mp hr
    dsimp [f]
    have hcalc : d - (k+(b+r)) = k-r := by omega
    rw [hcalc, min_eq_right (by omega)]
    omega
  have hsum : (∑ r ∈ Finset.range d, f r) = k^2 := by
    calc
      _ = ∑ r ∈ Finset.range (k+(b+k)), f r := by rw [← hdb]
      _ = (∑ r ∈ Finset.range k, f r) + ∑ r ∈ Finset.range (b+k), f (k+r) :=
        Finset.sum_range_add f k (b+k)
      _ = (∑ r ∈ Finset.range k, (k-r)) + ∑ r ∈ Finset.range k, r := by
        rw [Finset.sum_range_add (fun r => f (k+r)) b k, hl, hz, zero_add, hright]
      _ = k^2 := by
        rw [← Finset.sum_add_distrib]
        calc
          _ = ∑ _r ∈ Finset.range k, k := by
            apply Finset.sum_congr rfl
            intro r hr
            exact Nat.sub_add_cancel (Finset.mem_range.mp hr).le
          _ = k^2 := by simp [pow_two]
  simpa only [f] using hsum

/-- Counting all complete periods multiplies the mass by their number. -/
theorem periodic_weight_all (d k q : ℕ) (hk : 2*k ≤ d) :
    (∑ r ∈ Finset.range (q*d), (k - min (r%d) (d-r%d))) = q*k^2 := by
  let f := fun r : ℕ => k - min (r%d) (d-r%d)
  have hsum : (∑ r ∈ Finset.range (q*d), f r) = q*k^2 := by
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.succ_mul, Finset.sum_range_add f (q*d) d, ih, Nat.succ_mul]
        congr 1
        calc
          _ = ∑ r ∈ Finset.range d, (k - min r (d-r)) := by
            apply Finset.sum_congr rfl
            intro r hr
            have hrd := Finset.mem_range.mp hr
            simp [f, Nat.add_mod, Nat.mod_eq_of_lt hrd]
          _ = k^2 := periodic_weight_single d k hk
  simpa only [f] using hsum

/-- The composite-conductor even budget separates repeated depths,
even residue-degree weight, and remaining pairs of odd coordinates. -/
theorem weighted_half_sum {ι : Type*} (s : Finset ι) (f a : ι → ℕ) :
    (∑ i ∈ s, f i * a i) / 2 =
      (∑ i ∈ s, f i * (a i / 2)) +
      (∑ i ∈ s, (a i % 2) * (f i / 2)) +
      (∑ i ∈ s, (a i % 2) * (f i % 2)) / 2 := by
  have point (i : ι) :
      f i * a i = 2 * (f i * (a i / 2) + (a i % 2) * (f i / 2)) +
        (a i % 2) * (f i % 2) := by
    calc
      _ = f i * (2*(a i / 2)) + (a i % 2) * f i := by
        conv_lhs => rw [show a i = 2*(a i / 2) + a i % 2 by omega]
        ring
      _ = f i * (2*(a i / 2)) + (a i % 2) * (2*(f i / 2) + f i % 2) := by
        congr 1
        exact congrArg ((a i % 2) * ·) (by omega)
      _ = _ := by ring
  have htotal :=
    Finset.sum_congr (s₁ := s) (s₂ := s) rfl (fun i _ => point i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at htotal
  omega

end Yamamura.HighConductorBlock

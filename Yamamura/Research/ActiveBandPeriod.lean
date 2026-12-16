module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.Nat.Factorization.Induction

/-! # Cyclotomic resultants at roots fixed by all conductor primes -/

@[expose] public section

namespace Yamamura.Research.ActiveBandPeriod

open Polynomial

variable {K : Type*} [Field K]

/-- Every divisor fixes the given point, including the scalar evaluation of
the geometric sum at 1, when its prime factors do. -/
private theorem divisor_fixed {d : ℕ} {x : K} (hd : 0 < d)
    (h : ∀ q : ℕ, q.Prime → q ∣ d → x ^ q = x ∧ (x = 1 → (q : K) = 1))
    (j : ℕ) (hj : j ∣ d) : x ^ j = x ∧ (x = 1 → (j : K) = 1) := by
  induction j using induction_on_primes with
  | zero => simp_all
  | one => simp
  | prime_mul p a hp ih =>
    have hpd := (dvd_mul_right p a).trans hj
    have had := (dvd_mul_left a p).trans hj
    obtain ⟨hx, hsc⟩ := h p hp hpd
    obtain ⟨hy, hsa⟩ := ih had
    exact ⟨by rw [pow_mul, hx, hy], fun he => by rw [Nat.cast_mul, hsc he, hsa he, one_mul]⟩

/-- Fixing the prime divisors separately forces the individual cyclotomic
value to be 1. The additional condition at the point 1 is explicit. -/
theorem eval_cyclotomic_fixed {x : K} {d : ℕ} (hd : 1 < d)
    (h : ∀ q : ℕ, q.Prime → q ∣ d → x ^ q = x ∧ (x = 1 → (q : K) = 1)) :
    (cyclotomic d K).eval x = 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hpos : 0 < d := by omega
    obtain ⟨hx, hc⟩ := divisor_fixed hpos h d dvd_rfl
    have hgeom : ∑ j ∈ Finset.range d, x ^ j = 1 := by
      by_cases he : x = 1
      · simpa [he] using hc he
      · apply mul_right_cancel₀ (sub_ne_zero.mpr he)
        rw [geom_sum_mul, hx, one_mul]
    have hprod := congrArg (eval x) (prod_cyclotomic_eq_geom_sum hpos K)
    rw [eval_prod, eval_finsetSum] at hprod
    simp only [eval_pow, eval_X, hgeom] at hprod
    rw [Finset.prod_eq_single d] at hprod
    · exact hprod
    · intro j hj hjd
      obtain ⟨hj1, hjm⟩ := Finset.mem_erase.mp hj
      have hdiv := Nat.dvd_of_mem_divisors hjm
      have hjpos := Nat.pos_of_dvd_of_pos hdiv hpos
      exact ih j (lt_of_le_of_ne (Nat.le_of_dvd hpos hdiv) hjd) (by omega)
        (fun q hq hqj => h q hq (hqj.trans hdiv))
    · intro he
      exact (he (Finset.mem_erase.mpr ⟨by omega, d.mem_divisors_self hpos.ne'⟩)).elim

/-- Descend the exact value to the coefficient field. A nonzero polynomial
whose roots in a splitting field obey the preceding fixed-point condition
has a nonzero square resultant for every conductor greater than two. -/
theorem resultant_square {k : Type*} [Field k] (φ : k →+* K) (f : k[X])
    {d : ℕ} (hd : 2 < d) (hf : f ≠ 0) (hs : (f.map φ).Splits)
    (h : ∀ x ∈ (f.map φ).roots, ∀ q : ℕ, q.Prime → q ∣ d →
      x ^ q = x ∧ (x = 1 → (q : K) = 1)) :
    (cyclotomic d k).resultant f ≠ 0 ∧ IsSquare ((cyclotomic d k).resultant f) := by
  have heven := Nat.totient_even hd
  have hprod : ((f.map φ).roots.map (eval · (cyclotomic d K))).prod = 1 := by
    apply Multiset.prod_eq_one
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact eval_cyclotomic_fixed (by omega) (h x hx)
  have he : f.resultant (cyclotomic d k) = f.leadingCoeff ^ d.totient := by
    apply φ.injective
    rw [← resultant_map_map, map_cyclotomic, ← natDegree_map_eq_of_injective φ.injective f,
      map_pow, ← leadingCoeff_map_of_injective φ.injective f, natDegree_cyclotomic,
      resultant_eq_prod_eval _ _ _ (natDegree_cyclotomic d K).le hs, hprod, mul_one]
  rw [resultant_comm, he, natDegree_cyclotomic, (heven.mul_right _).neg_one_pow, one_mul]
  exact ⟨pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf), heven.isSquare_pow _⟩

end Yamamura.Research.ActiveBandPeriod

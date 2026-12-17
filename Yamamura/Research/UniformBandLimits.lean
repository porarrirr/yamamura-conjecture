module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.BandResultants
import all Yamamura.Research.BandResultants

/-! # Local invisibility of the full integral product

A period in the multiplicative group fixes each nonidentity root
of the reduction. Only an actual root at 1 needs the characteristic
in the period. The degree of the second polynomial may drop.
-/

@[expose] public section

namespace Yamamura.Research.UniformBandLimits

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct

variable {K : Type*} [Field K]

/-- The identity is tested separately. Repeated roots are allowed. -/
theorem geom_value {n : ℕ} {x : K} (hx : x^n = x)
    (hone : x = 1 → (n : K) = 1) : eval x (geomPoly K n) = 1 := by
  simp only [geomPoly, eval_finsetSum, eval_pow, eval_X]
  by_cases h : x = 1
  · simpa [h] using hone h
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [geom_sum_mul, hx, one_mul]

/-- A degree bound N may still be used after reduction, since the
geometric polynomial is monic. -/
theorem resultant_one {n N : ℕ} (hn : Odd n) (A : K[X]) (hN : A.natDegree ≤ N)
    (hs : A.Splits) (hc : A.leadingCoeff^(n-1) = 1)
    (hp : ∀ x ∈ A.roots, x^n = x) (hi : 1 ∈ A.roots → (n : K) = 1) :
    (geomPoly K n).resultant A (n-1) N = 1 := by
  have hn1 : 1 ≤ n := by obtain ⟨j,hj⟩ := hn; omega
  have he : Even ((n-1)*A.natDegree) := by
    obtain ⟨j,hj⟩ := hn
    rw [show n-1 = 2*j by omega, mul_assoc]
    exact even_two_mul _
  have hcoeff : (geomPoly K n).coeff (n-1) = 1 := by
    simp only [geomPoly, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, ite_eq_left (show n-1 < n by omega)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hN
  rw [hk, resultant_add_right_deg _ _ _ _ k le_rfl, hcoeff, one_pow, one_mul,
    resultant_comm, he.neg_one_pow, one_mul,
    resultant_eq_prod_eval A _ _ (natDegree_geomPoly K hn1).le hs, hc, one_mul]
  apply Multiset.prod_eq_one
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
  exact geom_value (hp x hx) (fun h => hi (h ▸ hx))

/-- The geometric length n can be a proper divisor of the truncation
degree. Keep the same integer polynomial F for every length. -/
theorem divisor_product_one {n : ℕ} (hn : Odd n) (f : ℤ →+* K) (F : ℤ[X]) (A : K[X])
    (ha : F.map f = A) (hs : A.Splits) (hc : A.leadingCoeff^(n-1) = 1)
    (hp : ∀ x ∈ A.roots, x^n = x) (hi : 1 ∈ A.roots → (n : K) = 1) :
    (∏ d ∈ n.divisors.erase 1, f ((cyclotomic d ℤ).resultant F)) = 1 := by
  have hn1 : 1 ≤ n := by obtain ⟨j,hj⟩ := hn; omega
  have hprod : ∏ d ∈ n.divisors.erase 1, (cyclotomic d ℤ).leadingCoeff ≠ 0 := by
    simp [(cyclotomic.monic _ ℤ).leadingCoeff]
  have hmap : (geomPoly ℤ n).map f = geomPoly K n := by
    simp [geomPoly, Polynomial.map_sum]
  have hN : A.natDegree ≤ F.natDegree := by
    rw [← ha]
    exact natDegree_map_le
  rw [← map_prod]
  rw [← resultant_prod_left _ _ _ _ hprod le_rfl, prod_cyclotomic_eq_geom_sum hn1 ℤ]
  change f ((geomPoly ℤ n).resultant F) = 1
  rw [natDegree_geomPoly ℤ hn1, ← resultant_map_map, hmap, ha]
  exact resultant_one hn A hN hs hc hp hi

/-- If the exponents at every divisor fix the roots of the reduction
and its leading coefficient, all integral conductor factors are 1 in
the residue field. No factor is divided out before proving it is a unit. -/
theorem all_conductors_one {n : ℕ} (hn : 1 < n) (f : ℤ →+* K) (A : K[X])
    (ha : (integralPoly n (denominator n)).map f = A) (hs : A.Splits)
    (hp : ∀ s : ℕ, s ∣ n → 1 < s → Odd s ∧ A.leadingCoeff^(s-1) = 1 ∧
       (∀ x ∈ A.roots, x^s = x) ∧ (1 ∈ A.roots → (s : K) = 1)) :
    f (conductorProduct n) = 1 ∧
      ∀ d : ℕ, d ∣ n → 1 < d →
        f ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))) = 1 := by
  have step (s : ℕ) (hd : s ∣ n) (h1 : 1 < s) :
      (∏ d ∈ s.divisors.erase 1,
        f ((cyclotomic d ℤ).resultant (integralPoly n (denominator n)))) = 1 := by
    obtain ⟨ho,hc,hx,hi⟩ := hp s hd h1
    exact divisor_product_one ho f _ A ha hs hc hx hi
  constructor
  · rw [conductorProduct, map_prod]
    exact step n (dvd_refl _) hn
  · intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd h1
      have he := step d hd h1
      rw [Finset.prod_eq_single d] at he
      · exact he
      · intro b hb hbd
        obtain ⟨hb1,hbmem⟩ := Finset.mem_erase.mp hb
        have hdiv := (Nat.mem_divisors.mp hbmem).1
        have hpos := Nat.pos_of_dvd_of_pos hdiv (by omega)
        have hle := Nat.le_of_dvd (by omega : 0 < d) hdiv
        exact ih b (by omega) (dvd_trans hdiv hd) (by omega)
      · intro hnot
        exact (hnot (Finset.mem_erase.mpr
          ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩⟩)).elim

end Yamamura.Research.UniformBandLimits

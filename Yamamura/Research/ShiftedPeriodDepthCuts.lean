import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Arithmetic kernels for the depth-one norm/torus cut and depth-two
rational-gap cut. The counting and local discriminant arguments are in
the companion note. -/

namespace Yamamura.Research.ShiftedPeriodDepthCuts

theorem normTorusOrdersProductBound {a b t : ℕ} (ht : 0 < t) (ha : a ∣ t)
    (hb : b ∣ t) (hd : a.gcd b ≤ 2) : a * b ≤ 2 * t := by
  have hlt := Nat.le_of_dvd ht (Nat.lcm_dvd ha hb)
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul hd hlt

theorem ordersFromPowers {G : Type*} [Monoid G] {x : G} {r : ℕ} (hr : 0 < r)
    (h : x ^ (r * (r + 2)) = 1) :
    orderOf (x ^ r) * orderOf (x ^ (r + 2)) ≤ 2 * orderOf x := by
  have h₁ : orderOf (x ^ r) ∣ r + 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rwa [← pow_mul]
  have h₂ : orderOf (x ^ (r + 2)) ∣ r := by
    apply orderOf_dvd_of_pow_eq_one
    rwa [← pow_mul, mul_comm (r + 2)]
  have hA : orderOf (x ^ r) ∣ orderOf x := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hB : orderOf (x ^ (r + 2)) ∣ orderOf x := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hdiv₁ := dvd_trans (Nat.gcd_dvd_left (orderOf (x ^ r)) (orderOf (x ^ (r + 2)))) h₁
  have hdiv₂ := dvd_trans (Nat.gcd_dvd_right (orderOf (x ^ r)) (orderOf (x ^ (r + 2)))) h₂
  have hE : (orderOf (x ^ r)).gcd (orderOf (x ^ (r + 2))) ∣ 2 := by
    simpa using Nat.dvd_sub hdiv₁ hdiv₂
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by positivity, h⟩
  exact normTorusOrdersProductBound hfin.orderOf_pos hA hB (Nat.le_of_dvd (by decide) hE)

theorem rational_gap {a b c d X : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hX : 0 < X) (hbX : b ≤ 2 * X) (hdX : d ≤ 2 * X)
    (hne : a * d ≠ c * b) :
    (1 : ℚ) / (4 * (X : ℚ)^2) ≤ |(a : ℚ)/b - (c : ℚ)/d| := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hx' : (0 : ℚ) < X := by exact_mod_cast hX
  have hbx' : (b : ℚ) ≤ 2 * (X : ℚ) := by exact_mod_cast hbX
  have hdx' : (d : ℚ) ≤ 2 * (X : ℚ) := by exact_mod_cast hdX
  have h1 : (1 : ℤ) ≤ |a * d - c * b| := by
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
    omega
  have h1' : (1 : ℚ) ≤ |(a : ℚ) * d - (c : ℚ) * b| := by exact_mod_cast h1
  rw [div_sub_div _ _ hb'.ne' hd'.ne', mul_comm (b : ℚ) (c : ℚ),
    abs_div, abs_of_pos (mul_pos hb' hd')]
  apply le_trans _ (div_le_div_of_nonneg_right h1' (by positivity))
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  calc
    (b : ℚ) * d ≤ (2 * (X : ℚ)) * (2 * (X : ℚ)) :=
      mul_le_mul hbx' hdx' hd'.le (by positivity)
    _ = 4 * (X : ℚ)^2 := by ring

theorem square_gap_abs {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x z H W X p : K} (hx : 1 ≤ x) (hz : 1 ≤ z) (hH : |H| ≤ W)
    (hX : 0 < X) (hp : X ≤ p) (heq : z ^ 2 - x ^ 2 = H / p ^ 2) :
    |z - x| ≤ W / X ^ 2 := by
  have hp0 : 0 < p := lt_of_lt_of_le hX hp
  have hs : 1 ≤ z + x := by linarith
  have hs' : 0 ≤ z + x := by linarith
  have hp2 : 0 < p ^ 2 := pow_pos hp0 _
  calc
    |z - x| = |z - x| * 1 := by ring
    _ ≤ |z - x| * (z + x) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = |(z-x)*(z+x)| := by rw [abs_mul, abs_of_nonneg hs']
    _ = |H / p^2| := by rw [show (z-x)*(z+x) = z^2-x^2 by ring, heq]
    _ = |H| / p^2 := by rw [abs_div, abs_of_pos hp2]
    _ ≤ W / p^2 := div_le_div_of_nonneg_right hH hp2.le
    _ ≤ W / X^2 :=
      div_le_div_of_nonneg_left ((abs_nonneg H).trans hH) (pow_pos hX _)
        (pow_le_pow_left₀ hX.le hp _)

theorem prime_denominator_unique {s t p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hs : ¬ p ∣ s) (heq : s * q = t * p) : p = q := by
  have hd : p ∣ s * q := heq ▸ (dvd_mul_left p t)
  exact ((Nat.dvd_prime hq).mp ((hp.dvd_mul.mp hd).resolve_left hs)).resolve_left hp.ne_one

theorem interval_step_bound (a : ℕ → ℚ) (r : ℕ) (δ W : ℚ)
    (hd : ∀ k < r, δ ≤ a (k + 1) - a k) (hW : a r - a 0 ≤ W) :
    (r : ℚ) * δ ≤ W := by
  have aux : ∀ k ≤ r, (k : ℚ) * δ ≤ a k - a 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h₁ := ih (by omega)
      have h₂ := hd k (by omega)
      push_cast
      linarith
  exact (aux r (le_refl r)).trans hW

theorem primeOddPartSplitCut {n p q k : ℕ} (hq : 0 < q) (hk : 1 ≤ k)
    (hn : n + 3 = 4 * q) (hp : p = 2 * q * k + 1) : n < 3 * p := by
  have hh := Nat.mul_le_mul_left (2 * q) hk
  nlinarith

theorem threePrimeOddPartSplitCut {n p q k e : ℕ} (hq : 5 ≤ q) (hk : 1 ≤ k)
    (hn : n + 3 = 12 * q) (hp : p = 2 * q * k + 1) (he : 1 ≤ e) :
    ¬ (3 * p^e ≤ n ∧ n < 4 * p^e) := by
  rintro ⟨hl, hu⟩
  by_cases he' : e = 1
  · subst e
    simp only [pow_one] at hl hu
    by_cases hk' : k = 1
    · subst k
      simp only [mul_one] at hp
      omega
    · have hs := Nat.mul_le_mul_left (2*q) (show 2 ≤ k by omega)
      nlinarith
  · have he2 : 2 ≤ e := by omega
    have hp0 : 0 < p := by omega
    have hps : p^2 ≤ p^e := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le he2
      rw [pow_add]
      exact Nat.le_mul_of_pos_right _ (pow_pos hp0 _)
    have hs := Nat.mul_le_mul_left (2*q) hk
    have hpq : 2*q+1 ≤ p := by omega
    have hsq := Nat.pow_le_pow_left hpq 2
    nlinarith

theorem norm_half_period {G : Type*} [Monoid G] {x y : G} {m k : ℕ}
    (h : x ^ (4*m) = 1) (hy : y = x ^ (2*k)) : y ^ (2*m) = 1 := by
  rw [hy, ← pow_mul, show (2*k)*(2*m) = (4*m)*k by ring, pow_mul, h, one_pow]

theorem order_four_trace {K : Type*} [Field K] {x : K} (h : x^4 = 1) :
    x + x⁻¹ = 2 ∨ x + x⁻¹ = -2 ∨ x + x⁻¹ = 0 := by
  have hsq : (x^2)^2 = 1 := by simpa [← pow_mul] using h
  rcases sq_eq_one_iff.mp hsq with h2 | h2
  · rcases sq_eq_one_iff.mp h2 with h1 | h1
    · left
      rw [h1, inv_one]
      ring
    · right; left
      rw [h1, inv_neg, inv_one]
      ring
  · right; right
    have hp : x * (-x) = 1 := by
      rw [mul_neg, ← pow_two, h2, neg_neg]
    rw [inv_eq_of_mul_eq_one_right hp, add_neg_cancel]

theorem shallowSquareIndexLtFour {n p m t idx : ℕ}
    (hn : n + 3 = 12 * m) (hm : m ≤ t)
    (hindex : p^2 - 1 = idx*t) (hband : 3*p^2 ≤ n) : idx < 4 := by
  by_contra! h
  have hh := Nat.mul_le_mul_right t h
  have hb : p^2 - 1 ≤ p^2 := Nat.sub_le _ _
  nlinarith

theorem shallowSquareIndexLtTwo {n p m t idx : ℕ}
    (hn : n + 3 = 4 * m) (hm : m ≤ t)
    (hindex : p^2 - 1 = idx*t) (hband : 3*p^2 ≤ n) : idx < 2 := by
  by_contra! h
  have hh := Nat.mul_le_mul_right t h
  have hb : p^2 - 1 ≤ p^2 := Nat.sub_le _ _
  nlinarith

open Finset

theorem bandEdgeNumerator {R : Type*} [CommRing R] {a b : R} {n j : ℕ}
    (h : a ^ (n + j) = b ^ 4) :
    a ^ j * ((∑ i ∈ range n, a ^ i) * (a - 1)) = b ^ 4 - a ^ j := by
  rw [geom_sum_mul, mul_sub, mul_one, mul_comm (a ^ j), ← pow_add, h]

theorem cubicEdgeDifference {R : Type*} [CommRing R] {a b : R}
    (hs : 2 * (a + b) = -3) (hp : a * b = 3) :
    16 * (b ^ 4 - a ^ 3) = -78 * a - 171 := by
  have ha₂ : 2 * a^2 = -3*a - 6 := by linear_combination a*hs - 2*hp
  have hb₂ : 2 * b^2 = -3*b - 6 := by linear_combination b*hs - 2*hp
  have ha₃ : 4 * a^3 = -3*a + 18 := by linear_combination (2*a)*ha₂ - 3*ha₂
  have hb₃ : 4 * b^3 = -3*b + 18 := by linear_combination (2*b)*hb₂ - 3*hb₂
  have hb₄ : 8 * b^4 = 45*b + 18 := by
    linear_combination (4*b^2)*hb₂ - 3*hb₃ - 12*hb₂
  linear_combination 2*hb₄ - 4*ha₃ + 45*hs

theorem cubicEdgeNorm {R : Type*} [CommRing R] {a b : R}
    (hs : 2 * (a + b) = -3) (hp : a * b = 3) :
    256 * ((b^4-a^3)*(a^4-b^3)) = 27486 := by
  have hs' : 2*(b+a) = -3 := by simpa [add_comm b a] using hs
  have hp' : b*a = 3 := by simpa [mul_comm b a] using hp
  calc
    256 * ((b^4-a^3)*(a^4-b^3)) = (16*(b^4-a^3))*(16*(a^4-b^3)) := by ring
    _ = (-78*a-171)*(-78*b-171) := by
      rw [cubicEdgeDifference hs hp, cubicEdgeDifference hs' hp']
    _ = 27486 := by linear_combination 6669*hs + 6084*hp

theorem cubicEdgeDenominator {R : Type*} [CommRing R] {a b : R}
    (hs : 2 * (a + b) = -3) (hp : a * b = 3) :
    2 * ((a*b)^3*(a-1)*(b-1)) = 297 := by
  calc
    2 * ((a*b)^3*(a-1)*(b-1)) = (a*b)^3*(2*(a*b)-2*(a+b)+2) := by ring
    _ = 297 := by rw [hs, hp]; norm_num

def scaledPowerCoeff : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let (u, v) := scaledPowerCoeff n
    (-12 * v, u - 3 * v)

theorem scaledPowerCoeff_correct {R : Type*} [CommRing R] {z : R}
    (h : z^2 = -3*z - 12) (n : ℕ) :
    z^n = ((scaledPowerCoeff n).1 : R) + ((scaledPowerCoeff n).2 : R)*z := by
  induction n with
  | zero => simp [scaledPowerCoeff]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [scaledPowerCoeff]
    push_cast
    calc
      (((scaledPowerCoeff n).1 : R) + ((scaledPowerCoeff n).2 : R)*z)*z =
        ((scaledPowerCoeff n).1 : R)*z + ((scaledPowerCoeff n).2 : R)*z^2 := by ring
      _ = -12 * ((scaledPowerCoeff n).2 : R) +
        (((scaledPowerCoeff n).1 : R) - 3 * ((scaledPowerCoeff n).2 : R))*z := by
        rw [h]
        ring

theorem scaledPower_edge_coeff_four : scaledPowerCoeff 4 = (36, 45) := by decide

theorem scaledPower_edge_coeff_eleven : scaledPowerCoeff 11 = (-930204, -58563) := by decide

end Yamamura.Research.ShiftedPeriodDepthCuts

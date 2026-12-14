module

public import Yamamura.Research.OddSquareGalois
public import Yamamura.Research.TruncatedLogConductorProduct
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Residue-degree-weighted polarization of odd contacts

The rows here are the prime ideals of either conductor over one rational
prime. The residue degrees, rather than a splitting assumption, account for
the repetitions. The comparison with ideal arithmetic, the Hilbert product
formula and the finite-field character-sum estimate are separate paper steps.
-/

public section
namespace Yamamura.Research.PrimeRationalPolarization

/-- The local exponent of the Euclidean ideal intersection, with a
finite step budget. It is bounded by the ordinary gcd depth. -/
def overlap : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, x, y => min x y - overlap k (min x y) (x-y + (y-x))

theorem overlap_le (k x y : ℕ) : overlap k x y ≤ min x y := by
  cases k <;> simp [overlap]

private theorem square_bit (a : ℕ) : a * a % 2 = a % 2 := by
  rw [Nat.mul_mod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> rw [h]

private theorem step_bit {x y z : ℕ} (hz : z ≤ x) (h : z % 2 = x * y % 2) :
    (x - z) % 2 = x * (x + y) % 2 := by
  rw [Nat.mul_add, Nat.add_mod, square_bit]
  omega

/-- Each positive gcd depth decreases the sum of the two input depths. -/
theorem overlap_bit (k x y : ℕ) (hk : x + y ≤ k) :
    overlap k x y % 2 = x * y % 2 := by
  induction k generalizing x y with
  | zero =>
    have : x = 0 := by omega
    simp [overlap, this]
  | succ k ih =>
    by_cases h : min x y = 0
    · rcases (show x = 0 ∨ y = 0 by omega) with hx | hy
      · simp [hx, overlap]
      · simp [hy, overlap]
    let a := min x y
    let b := x-y + (y-x)
    have hab : a + b ≤ k := by unfold a b; omega
    have hle : overlap k a b ≤ a := (overlap_le k a b).trans (min_le_left _ _)
    have hxy : x * y = a * (a + b) := by
      rcases le_total x y with hxy | hyx
      · rw [show a = x by unfold a; omega, show x + b = y by unfold b; omega]
      · rw [show a = y by unfold a; omega, show y + b = x by unfold b; omega,
          Nat.mul_comm]
    rw [hxy]
    exact step_bit hle (ih a b hab)

variable {ι : Type*} [DecidableEq ι]

private theorem sum_bits (s : Finset ι) (a b : ι → ℕ)
    (h : ∀ i ∈ s, a i % 2 = b i % 2) :
    (∑ i ∈ s, a i) % 2 = (∑ i ∈ s, b i) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Nat.add_mod, Nat.add_mod (b x)]
    rw [h x (Finset.mem_insert_self _ _), ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- One uncorrected sign, the other f_i−1 geometric copies of the same
place, and all other places with their full residue multiplicities. -/
def corrected (k : ℕ) (s : Finset ι) (f v : ι → ℕ) (i : ι) : ℕ :=
  v i + (f i - 1) * overlap k (v i) (v i) +
    ∑ j ∈ s.erase i, f j * overlap k (v i) (v j)

theorem corrected_bit (k : ℕ) (s : Finset ι) (f v : ι → ℕ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, v i + v j ≤ k)
    {i : ι} (hi : i ∈ s) (hf : 0 < f i) :
    corrected k s f v i % 2 = (v i * ∑ j ∈ s, f j * v j) % 2 := by
  let g := fun j => f j * overlap k (v i) (v j)
  have hself : overlap k (v i) (v i) % 2 = v i % 2 :=
    (overlap_bit _ _ _ (hk i hi i hi)).trans (square_bit _)
  have hfirst :
      (v i + (f i - 1) * overlap k (v i) (v i)) % 2 = g i % 2 := by
    unfold g
    generalize f i = m at *
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.succ_sub_one, Nat.succ_mul, Nat.add_comm (v i), Nat.add_mod,
        Nat.add_mod (m * _), hself]
  calc
    _ = (∑ j ∈ s, g j) % 2 := by
      rw [← Finset.add_sum_erase s g hi, corrected, Nat.add_mod,
        Nat.add_mod (g i), hfirst]
    _ = (∑ j ∈ s, v i * (f j * v j)) % 2 := by
      apply sum_bits
      intro j hj
      unfold g
      rw [Nat.mul_left_comm (v i) (f j), Nat.mul_mod, Nat.mul_mod (f j) (v i * v j),
        overlap_bit _ _ _ (hk i hi j hj)]
    _ = _ := by rw [Finset.mul_sum]

/-- An arbitrary collection of local sign bits after collision correction. -/
def score (k : ℕ) (s : Finset ι) (f v sign : ι → ℕ) : ℕ :=
  ∑ i ∈ s, sign i * corrected k s f v i

theorem score_bit (k : ℕ) (s : Finset ι) (f v sign : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) (hk : ∀ i ∈ s, ∀ j ∈ s, v i + v j ≤ k) :
    score k s f v sign % 2 =
      ((∑ i ∈ s, sign i * v i) * ∑ j ∈ s, f j * v j) % 2 := by
  rw [score, Finset.sum_mul]
  apply sum_bits
  intro i hi
  rw [Nat.mul_assoc, Nat.mul_mod, Nat.mul_mod (sign i) (v i * _),
    corrected_bit _ _ _ _ hk hi (hf i hi)]

/-- No finite-field estimates are required when both linear orientations
are available. The two local parameters are inverses *at this prime*. -/
theorem reciprocal_pair {F : Type*} [Field F] (t x : F) (ht : t ≠ 0) :
    (1 + t * x) * (t⁻¹ + x) * t = (1 + t * x) ^ 2 := by
  rw [mul_assoc, add_mul t⁻¹ x t, inv_mul_cancel₀ ht, mul_comm x t, pow_two]

/-- A nonzero square has character +1. The depth is applied only after
the base nonresidue has been raised to the residue degree. -/
theorem reciprocal_sign {F : Type*} [Field F] (χ : F →* ℤ) (t x : F)
    (ht : t ≠ 0) (f : ℕ) (hχ : χ t = (-1 : ℤ) ^ f)
    (hu : χ (1 + t * x) ^ 2 = 1) :
    χ (1 + t * x) * χ (t⁻¹ + x) = (-1 : ℤ) ^ f := by
  have h : χ (1 + t * x) * χ (t⁻¹ + x) * χ t = 1 := by
    rw [← map_mul, ← map_mul, reciprocal_pair _ _ ht, map_pow, hu]
  have hh : χ t * χ t = 1 := by
    rw [hχ, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    _ = χ (1 + t * x) * χ (t⁻¹ + x) * χ t * χ t := by
      rw [mul_assoc, hh, mul_one]
    _ = _ := by rw [h, one_mul, hχ]

/-- At a rational prime of odd total depth, the two selected linear
orientations have opposite signs, even with multiple contacts. -/
theorem reciprocal_odd {α : Type*} (s : Finset α) (f v : α → ℕ) (a b : α → ℤ)
    (hpair : ∀ i ∈ s, a i * b i = (-1 : ℤ) ^ f i)
    (ho : Odd (∑ i ∈ s, f i * v i)) :
    (∏ i ∈ s, a i ^ v i) * (∏ i ∈ s, b i ^ v i) = -1 := by
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ i ∈ s, (-1 : ℤ) ^ (f i * v i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [← mul_pow, hpair i hi, pow_mul]
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, ho.neg_one_pow]

/-- Local count in either prescribed sign cell after coupling the two
orientations. At most r nonzero residues were removed in either cell. -/
theorem reciprocal_count (p r z : ℕ)
    (hr : 4 * r + 3 ≤ p) (hz : p ≤ 2 * (z + r) + 1) :
    p - r ≤ 3 * z := by
  omega

/-- If a third of the pairs have negative product, at least one in six
individual signs is negative. -/
theorem paired_count {pairs disagree left right : ℕ}
    (h : pairs ≤ 3 * disagree) (hc : disagree ≤ left + right) :
    2 * pairs ≤ 6 * (left + right) := by
  omega

/-- The numerical part of the quadratic-extension selector. The character
sum bound itself and the contact-degree estimate are not inputs from Lean. -/
theorem enough_negative {p m z : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hdeg : m ≤ p - 2) (hWeil : p * p ≤ 2 * z + m + (m-1) * p) :
    p + 1 ≤ z := by
  have h : m-1 + 3 ≤ p := by omega
  have h' := Nat.mul_le_mul_right p h
  rw [Nat.add_mul] at h'
  omega

/-- The endpoint uses explicit hypotheses identifying the actual full
conductor exponents. A negative corrected score need not identify a prime. -/
theorem symmetric_of_odd_score {q k : ℕ} (hq : 3 ≤ q) (ho : Odd q)
    (P : Finset ℕ) (s : ℕ → Finset ι) (f v sign : ℕ → ι → ℕ)
    (hf : ∀ p ∈ P, ∀ i ∈ s p, 0 < f p i)
    (hk : ∀ p ∈ P, ∀ i ∈ s p, ∀ j ∈ s p, v p i + v p j ≤ k)
    (hdepth : ∀ p ∈ P, (∑ i ∈ s p, f p i * v p i) =
      (TruncatedLogConductorProduct.conductorProduct (q ^ 2)).natAbs.factorization p)
    (hneg : (∑ p ∈ P, score k (s p) (f p) (v p) (sign p)) % 2 = 1) :
    Nonempty ((truncatedLog (q ^ 2)).Gal ≃* Equiv.Perm (Fin (q ^ 2))) := by
  apply (OddSquare.galois_iff hq).mpr
  intro hsq
  have hzero : (∑ p ∈ P, score k (s p) (f p) (v p) (sign p)) % 2 =
      (∑ _p ∈ P, (0 : ℕ)) % 2 := by
    apply sum_bits
    intro p hp
    have heven : (∑ i ∈ s p, f p i * v p i) % 2 = 0 := by
      rw [hdepth p hp]
      by_contra hn
      exact TruncatedLogConductorProduct.discr_not_isSquare_of_odd_conductorProduct
        (p := p) (pow_two q) ho (Nat.odd_iff.mpr (by omega)) hsq
    rw [score_bit _ _ _ _ _ (hf p hp) (hk p hp), Nat.mul_mod, heven, Nat.mul_zero]
  simp [hneg] at hzero

end Yamamura.Research.PrimeRationalPolarization

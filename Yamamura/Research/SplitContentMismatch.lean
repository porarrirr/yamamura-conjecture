module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Yamamura.Research.SplitContentMismatch

open scoped BigOperators

/-- An element of odd torsion is a square, with an explicit power as its root. -/
theorem square_of_odd_power {F : Type*} [CommMonoid F] (x : F)
    {n : ℕ} (hn : Odd n) (hx : x ^ n = 1) : IsSquare x := by
  obtain ⟨k, hk⟩ := hn.exists_bit1
  refine ⟨x ^ (k + 1), ?_⟩
  calc
    x = x ^ n * x := by rw [hx, one_mul]
    _ = x ^ (n + 1) := (pow_succ x n).symm
    _ = x ^ ((k + 1) + (k + 1)) := by congr 1; omega
    _ = x ^ (k + 1) * x ^ (k + 1) := pow_add _ _ _

/-- Inversion of an odd-order root changes its quadratic marker by `χ(-1)`. -/
theorem inverse_marker {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x : F) (hx0 : x ≠ 0) {n : ℕ} (hn : Odd n) (hx : x ^ n = 1) :
    quadraticChar F (1 - x⁻¹) =
      quadraticChar F (-1) * quadraticChar F (1 - x) := by
  have hs : IsSquare x⁻¹ := (square_of_odd_power x hn hx).inv
  have hc : quadraticChar F x⁻¹ = 1 :=
    (quadraticChar_one_iff_isSquare (inv_ne_zero hx0)).2 hs
  have hi : 1 - x⁻¹ = (-1) * x⁻¹ * (1 - x) := by
    field_simp
    ring
  rw [hi, map_mul, map_mul, hc, mul_one]

/-- The same marker law after the actual algebra norm of an odd-degree
extension. Neither norm multiplicativity nor the square condition is assumed
as a sign identity: both are proved from the field element. -/
theorem norm_inverse_marker {K L : Type*} [Field K] [Field L]
    [Fintype K] [DecidableEq K] [Algebra K L] [FiniteDimensional K L]
    (hf : Odd (Module.finrank K L)) (x : L) (hx0 : x ≠ 0)
    {n : ℕ} (hn : Odd n) (hx : x ^ n = 1) :
    quadraticChar K (Algebra.norm K (1 - x⁻¹)) =
      quadraticChar K (-1) * quadraticChar K (Algebra.norm K (1 - x)) := by
  have hs : IsSquare (Algebra.norm K x⁻¹) :=
    (square_of_odd_power x hn hx).inv.map (Algebra.norm K)
  have hc : quadraticChar K (Algebra.norm K x⁻¹) = 1 :=
    (quadraticChar_one_iff_isSquare
      (Algebra.norm_ne_zero_iff.mpr (inv_ne_zero hx0))).2 hs
  have hm : Algebra.norm K (-1 : L) = -1 := by
    have h := Algebra.norm_algebraMap (R := K) (S := L) (-1)
    simpa only [map_neg, map_one, hf.neg_one_pow] using h
  have hi : 1 - x⁻¹ = (-1) * x⁻¹ * (1 - x) := by
    field_simp
    ring
  simp only [hi, map_mul, hm, hc, mul_one]

/-- The split/inert content factors combine into the quadratic character of
`q`. Splitting in `K(√(-q))` is represented by the character of `-q`.
This identity is multiplicativity; it does not require a reciprocity assumption. -/
theorem quadratic_content_factor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (q : F) :
    quadraticChar F (-1) * quadraticChar F (-q) = quadraticChar F q := by
  have hm : quadraticChar F (-1) ^ 2 = 1 :=
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  have hn : -q = (-1) * q := by ring
  rw [hn, map_mul, ← mul_assoc, ← pow_two, hm, one_mul]

/-- If the two values of `χ(-q)` denote the split and inert alternatives,
their corresponding content factors are `χ(q)` in both cases. -/
theorem split_inert_content_factor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (q : F) (hq : q ≠ 0) :
    (if quadraticChar F (-q) = 1 then quadraticChar F (-1)
      else -quadraticChar F (-1)) = quadraticChar F q := by
  have h := quadratic_content_factor q
  rcases quadraticChar_dichotomy (neg_ne_zero.mpr hq) with hs | hi
  · simpa only [hs, ite_true, mul_one] using h
  · simpa [hi] using h

/-- Odd residue degrees disappear from valuation parity, even at arbitrary
depth and with arbitrarily many inverse pairs. -/
theorem odd_weight_sum_mod_two {ι : Type*} (s : Finset ι) (f a : ι → ℕ)
    (hf : ∀ i ∈ s, Odd (f i)) :
    (∑ i ∈ s, f i * a i) % 2 = (∑ i ∈ s, a i) % 2 := by
  rw [Finset.sum_nat_mod s 2 (fun i => f i * a i), Finset.sum_nat_mod s 2 a]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.mul_mod, Nat.odd_iff.mp (hf i hi), one_mul, Nat.mod_mod]

/-- For an even total rational depth, either coherent quadratic branch has
the same parity as their common integral content. -/
theorem min_mod_two_of_even_sum (A B : ℕ) (h : (A + B) % 2 = 0) :
    min A B % 2 = B % 2 := by
  have hp : A % 2 = B % 2 := by omega
  by_cases hab : A ≤ B
  · rw [min_eq_left hab, hp]
  · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hab))]

/-- Exact split inverse-pair compression. The weighted sums are the two
coherent quadratic branch valuations; their minimum is the content depth.
The remaining product retains precisely the inverse pairs of opposite depth
parity. No bounded-depth or single-parent hypothesis is used. -/
theorem split_pair_product {ι : Type*} (s : Finset ι)
    (f a b : ι → ℕ) (μ : ι → ℤ) (β : ℤ)
    (hf : ∀ i ∈ s, Odd (f i))
    (hμ : ∀ i ∈ s, μ i ^ 2 = 1) (hβ : β ^ 2 = 1)
    (heven : ((∑ i ∈ s, f i * a i) + (∑ i ∈ s, f i * b i)) % 2 = 0) :
    (∏ i ∈ s, μ i ^ a i * (β * μ i) ^ b i) =
      β ^ min (∑ i ∈ s, f i * a i) (∑ i ∈ s, f i * b i) *
        ∏ i ∈ s, μ i ^ ((a i + b i) % 2) := by
  have hp :
      (∑ i ∈ s, b i) % 2 =
        min (∑ i ∈ s, f i * a i) (∑ i ∈ s, f i * b i) % 2 := by
    rw [min_mod_two_of_even_sum _ _ heven]
    exact (odd_weight_sum_mod_two s f b hf).symm
  calc
    (∏ i ∈ s, μ i ^ a i * (β * μ i) ^ b i) =
        ∏ i ∈ s, β ^ b i * μ i ^ (a i + b i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [mul_pow, pow_add]
      ring
    _ = β ^ (∑ i ∈ s, b i) * ∏ i ∈ s, μ i ^ (a i + b i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ = β ^ min (∑ i ∈ s, f i * a i) (∑ i ∈ s, f i * b i) *
          ∏ i ∈ s, μ i ^ ((a i + b i) % 2) := by
      congr 1
      · calc
          β ^ (∑ i ∈ s, b i) = β ^ ((∑ i ∈ s, b i) % 2) := pow_eq_pow_mod _ hβ
          _ = β ^ (min (∑ i ∈ s, f i * a i) (∑ i ∈ s, f i * b i) % 2) := by rw [hp]
          _ = β ^ min (∑ i ∈ s, f i * a i) (∑ i ∈ s, f i * b i) :=
            (pow_eq_pow_mod _ hβ).symm
      · apply Finset.prod_congr rfl
        intro i hi
        exact pow_eq_pow_mod _ (hμ i hi)

/-- A single theorem connecting genuine field norms to the compressed split
formula. Each inverse pair may live in a different odd-degree extension.
The sole parity hypothesis is the even total weighted depth forced by a
square rational norm; the two branch depths and their minimum are explicit. -/
theorem norm_marker_product {ι K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (s : Finset ι) (x : (i : ι) → L i) (a b : ι → ℕ) {n : ℕ} (hn : Odd n)
    (hf : ∀ i ∈ s, Odd (Module.finrank K (L i)))
    (hx0 : ∀ i ∈ s, x i ≠ 0) (hx1 : ∀ i ∈ s, x i ≠ 1)
    (hxn : ∀ i ∈ s, x i ^ n = 1)
    (heven : ((∑ i ∈ s, Module.finrank K (L i) * a i) +
      (∑ i ∈ s, Module.finrank K (L i) * b i)) % 2 = 0) :
    (∏ i ∈ s,
      quadraticChar K (Algebra.norm K (1 - x i)) ^ a i *
      quadraticChar K (Algebra.norm K (1 - (x i)⁻¹)) ^ b i) =
      quadraticChar K (-1) ^ min
        (∑ i ∈ s, Module.finrank K (L i) * a i)
        (∑ i ∈ s, Module.finrank K (L i) * b i) *
      ∏ i ∈ s, quadraticChar K (Algebra.norm K (1 - x i)) ^ ((a i + b i) % 2) := by
  have hrewrite :
      (∏ i ∈ s,
        quadraticChar K (Algebra.norm K (1 - x i)) ^ a i *
        quadraticChar K (Algebra.norm K (1 - (x i)⁻¹)) ^ b i) =
      ∏ i ∈ s,
        quadraticChar K (Algebra.norm K (1 - x i)) ^ a i *
        (quadraticChar K (-1) * quadraticChar K (Algebra.norm K (1 - x i))) ^ b i := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [norm_inverse_marker (hf i hi) (x i) (hx0 i hi) hn (hxn i hi)]
  rw [hrewrite]
  apply split_pair_product s (fun i => Module.finrank K (L i)) a b
    (fun i => quadraticChar K (Algebra.norm K (1 - x i)))
    (quadraticChar K (-1)) hf
  · intro i hi
    exact quadraticChar_sq_one
      (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm (hx1 i hi))))
  · exact quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  · exact heven

end Yamamura.Research.SplitContentMismatch

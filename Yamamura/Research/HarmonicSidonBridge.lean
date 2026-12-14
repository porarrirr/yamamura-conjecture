module

public import Yamamura.Research.HarmonicSidon
public import Yamamura.Research.HarmonicRadial
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Yamamura.Research.ClearedTruncatedLog
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import all Yamamura.Research.HarmonicSidon

/-! # Multiplicative Sidon separation for odd truncated logarithms -/

public section
namespace Yamamura.Research.HarmonicSidon

open Polynomial ClearedTruncatedLog HarmonicRadial
open scoped ComplexConjugate

variable {n : ℕ}

private theorem clear_value (z : ℂ) (D : ℕ) (hd : ∀ k < n, k + 1 ∣ D) :
    aeval z (integralPoly n D) = (D : ℂ) * aeval z (Yamamura.truncatedLog n) := by
  rw [← aeval_map_algebraMap ℚ, map_integralPoly n D hd, map_mul, aeval_C, map_natCast]

/-- Transfer an equality of products to any primitive root after clearing
the denominators. This will be used in two different characteristics. -/
theorem transfer_products {K : Type*} [Field K] {ζ : ℂ} {w : K}
    (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (hw : IsPrimitiveRoot w n)
    (D : ℕ) (hd : ∀ k < n, k + 1 ∣ D) (a b c d : ℕ)
    (he : aeval (ζ ^ a) (Yamamura.truncatedLog n) * aeval (ζ ^ b) (Yamamura.truncatedLog n) =
      aeval (ζ ^ c) (Yamamura.truncatedLog n) * aeval (ζ ^ d) (Yamamura.truncatedLog n)) :
    aeval (w ^ a) (integralPoly n D) * aeval (w ^ b) (integralPoly n D) =
      aeval (w ^ c) (integralPoly n D) * aeval (w ^ d) (integralPoly n D) := by
  let f (k : ℕ) := (integralPoly n D).comp (X ^ k)
  let P := f a * f b - f c * f d
  have hp : aeval ζ P = 0 := by
    simp only [P, f, map_sub, map_mul, aeval_comp, map_pow, aeval_X, clear_value _ D hd]
    linear_combination (D : ℂ)^2 * he
  have hdvd : cyclotomic n ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hz hn]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) hp
  have hw' : aeval w (cyclotomic n ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hw.isRoot_cyclotomic hn
  have hv : aeval w P = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    rw [hQ, map_mul, hw', zero_mul]
  simpa only [P, f, map_sub, map_mul, aeval_comp, map_pow, aeval_X, sub_eq_zero] using hv

private def rest (n p : ℕ) : ℕ :=
  ∏ i ∈ (Finset.range n).erase (p - 1), (i + 1)

private theorem dvd_rest {p k : ℕ} (hk : k < n) (hne : k ≠ p - 1) :
    k + 1 ∣ rest n p :=
  Finset.dvd_prod_of_mem (fun i => i + 1) (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hk⟩)

private theorem clear_all {p : ℕ} (hp : 0 < p) :
    ∀ k < n, k + 1 ∣ p * rest n p := by
  intro k hk
  by_cases h : k = p - 1
  · rw [show k + 1 = p by omega]
    exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right (dvd_rest hk h) _

private theorem band_monomial {p : ℕ} {K : Type*} [Field K] [CharP K p]
    (hp : 0 < p) (hpn : p < n) (z : K) :
    aeval z (integralPoly n (p * rest n p)) = (rest n p : K) * z ^ p := by
  have hmem : p - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [integralPoly, map_add, aeval_C, map_natCast, Nat.cast_mul, CharP.cast_eq_zero K p,
    zero_mul, zero_add, map_sum, Finset.sum_eq_single_of_mem _ hmem]
  · rw [map_mul, aeval_C, map_natCast, map_pow, aeval_X, Nat.sub_add_cancel hp,
      Nat.mul_div_cancel_left _ hp]
  · intro i hi hne
    rw [map_mul, aeval_C, map_natCast, Nat.mul_div_assoc _ (dvd_rest (Finset.mem_range.mp hi) hne),
      Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, zero_mul]

/-- Equality of actual products forces equality of exponent sums on the
odd cycle. The auxiliary prime is selected by Bertrand. -/
theorem product_indices {ζ : ℂ} (hn : 3 ≤ n) (ho : Odd n) (hz : IsPrimitiveRoot ζ n)
    (a b c d : ℕ)
    (he : aeval (ζ ^ a) (Yamamura.truncatedLog n) * aeval (ζ ^ b) (Yamamura.truncatedLog n) =
      aeval (ζ ^ c) (Yamamura.truncatedLog n) * aeval (ζ ^ d) (Yamamura.truncatedLog n)) :
    (↑a : ZMod n) + ↑b = ↑c + ↑d := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hodd := Nat.odd_iff.mp ho
  have hpn : p < n := by omega
  have hnd : ¬p ∣ n := fun h =>
    hpn.ne' (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega))
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (n : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff n p).mp hnd⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hrest : (rest n p : K) ≠ 0 := by
    unfold rest
    rw [Nat.cast_prod, Finset.prod_ne_zero_iff]
    intro i hi
    obtain ⟨hne, hlt⟩ := Finset.mem_erase.mp hi
    have hil := Finset.mem_range.mp hlt
    intro h
    have hd := (CharP.cast_eq_zero_iff K p _).mp h
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    omega
  have h := transfer_products (by omega) hz hw (p * rest n p)
    (clear_all hp.pos) a b c d he
  simp only [band_monomial hp.pos hpn] at h
  have hm : (w ^ p) ^ (a + b) = (w ^ p) ^ (c + d) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hrest)
    rw [pow_add, pow_add, pow_right_comm w p a, pow_right_comm w p b,
      pow_right_comm w p c, pow_right_comm w p d]
    linear_combination h
  have hw' := hw.pow_of_coprime p (hp.coprime_iff_not_dvd.mpr hnd)
  have heq (k : ℕ) : (w ^ p) ^ (k % n) = (w ^ p) ^ k := by
    rw [hw'.eq_orderOf, pow_mod_orderOf]
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  exact hw'.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    ((heq _).trans (hm.trans (heq _).symm))

noncomputable section

private def gen (n : ℕ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)

variable [NeZero n]

private theorem gen_prim : IsPrimitiveRoot (gen n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

private theorem gen_root (i : ℕ) : (gen n ^ i)^n = 1 := by
  rw [pow_right_comm, gen_prim.pow_eq_one, one_pow]

private theorem gen_re (x : ZMod n) :
    (gen n ^ x.val).re = Real.cos (2 * Real.pi * ↑(fold x) / n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : (x.val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑n) =
      ↑(2 * Real.pi * ↑x.val / n) * Complex.I := by
    push_cast
    ring
  rw [gen, ← Complex.exp_nat_mul, h, Complex.exp_ofReal_mul_I_re]
  unfold fold
  rcases le_total x.val (n - x.val) with hl | hl
  · rw [min_eq_left hl]
  · rw [min_eq_right hl, Nat.cast_sub (ZMod.val_lt x).le]
    have hr : 2 * Real.pi * (↑n - ↑x.val) / ↑n = 2 * Real.pi - 2 * Real.pi * ↑x.val / ↑n := by
      field_simp
    rw [hr, Real.cos_two_pi_sub]

private theorem same_re {z w : ℂ} (hz : z ^ n = 1) (hw : w ^ n = 1) (h : z.re = w.re) :
    Complex.normSq (aeval z (Yamamura.truncatedLog n)) =
      Complex.normSq (aeval w (Yamamura.truncatedLog n)) := by
  have hq : Complex.normSq z = Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one hz (NeZero.ne n),
      Complex.norm_eq_one_of_pow_eq_one hw (NeZero.ne n)]
  rw [Complex.normSq_apply, Complex.normSq_apply, h, add_right_inj] at hq
  rcases eq_or_eq_neg_of_sq_eq_sq z.im w.im (by simpa only [pow_two] using hq) with him | him
  · rw [Complex.ext h him]
  · have hh : z = conj w := Complex.ext h him
    rw [hh, ← aeval_map_algebraMap ℝ _ (Yamamura.truncatedLog n), aeval_conj,
      Complex.normSq_conj, aeval_map_algebraMap]

private def shape (n : ℕ) (x : ZMod n) : ℝ :=
  Complex.normSq (aeval (gen n ^ x.val) (Yamamura.truncatedLog n))

private theorem shape_lt (x y : ZMod n) (h : fold x < fold y) : shape n y < shape n x := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hy : 2 * (fold y : ℝ) ≤ (n : ℝ) := by
    have hm : 2 * fold y ≤ n := by unfold fold; omega
    exact_mod_cast hm
  apply value_normSq_lt (NeZero.ne n) (gen_root _) (gen_root _)
  rw [gen_re, gen_re]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  · exact (div_lt_div_iff_of_pos_right hn).mpr
      (mul_lt_mul_of_pos_left (by exact_mod_cast h) (by positivity))

private theorem shape_profile : FoldProfile (shape n) := by
  refine ⟨?_, ?_, shape_lt⟩
  · intro x
    apply Complex.normSq_pos.mpr
    intro h
    have hr := value_re_pos (NeZero.ne n) (gen_root x.val)
    rw [h, Complex.zero_re] at hr
    exact lt_irrefl _ hr
  · intro x y h
    rcases h.eq_or_lt with he | hl
    · exact (same_re (gen_root y.val) (gen_root x.val) (by rw [gen_re, gen_re, he])).le
    · exact (shape_lt x y hl).le

private theorem shift_root (j : ℕ) (x : ZMod n) :
    gen n ^ ((2 : ZMod n) ^ j * x).val = (gen n ^ (2 ^ j)) ^ x.val := by
  have hx : (2 : ZMod n) ^ j * x = ((2 ^ j * x.val : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hx, ZMod.val_natCast, ← pow_mul]
  exact (show gen n ^ ((2 ^ j * x.val) % n) = _ by
    have hh := pow_mod_orderOf (gen n) (2 ^ j * x.val)
    rw [← gen_prim.eq_orderOf] at hh
    exact hh)

private theorem propagate (ho : Odd n) (a b c d : ZMod n)
    (he : aeval (gen n ^ a.val) (Yamamura.truncatedLog n) *
      aeval (gen n ^ b.val) (Yamamura.truncatedLog n) =
      aeval (gen n ^ c.val) (Yamamura.truncatedLog n) *
      aeval (gen n ^ d.val) (Yamamura.truncatedLog n)) (j : ℕ) :
    shape n (2^j * a) * shape n (2^j * b) = shape n (2^j * c) * shape n (2^j * d) := by
  have hd : ∀ k < n, k + 1 ∣ denominator n :=
    fun _ hk => Finset.dvd_lcm (Finset.mem_range.mpr hk)
  have hz := gen_prim (n := n)
  have h := transfer_products (Nat.pos_of_ne_zero (NeZero.ne n)) hz
    (hz.pow_of_coprime _ ((Nat.coprime_two_left.mpr ho).pow_left j))
    (denominator n) hd a.val b.val c.val d.val he
  simp only [clear_value _ _ hd] at h
  have hD : (denominator n : ℂ) ≠ 0 := by exact_mod_cast denominator_ne_zero n
  unfold shape
  rw [shift_root, shift_root, shift_root, shift_root, ← map_mul, ← map_mul]
  apply congrArg Complex.normSq
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  linear_combination h

omit [NeZero n] in
/-- Multiplicative Sidon theorem for the actual truncated logarithm:
two values, with repetition permitted, determine the unordered pair. -/
theorem harmonic_sidon (hn : 3 ≤ n) (ho : Odd n) {a b c d : ℂ}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (hc : c ^ n = 1) (hd : d ^ n = 1) :
    aeval a (Yamamura.truncatedLog n) * aeval b (Yamamura.truncatedLog n) =
      aeval c (Yamamura.truncatedLog n) * aeval d (Yamamura.truncatedLog n) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨?_, ?_⟩
  · let : NeZero n := ⟨by omega⟩
    have hg := gen_prim (n := n)
    obtain ⟨i, hi, rfl⟩ := hg.eq_pow_of_pow_eq_one ha
    obtain ⟨j, hj, rfl⟩ := hg.eq_pow_of_pow_eq_one hb
    obtain ⟨k, hk, rfl⟩ := hg.eq_pow_of_pow_eq_one hc
    obtain ⟨l, hl, rfl⟩ := hg.eq_pow_of_pow_eq_one hd
    intro he
    have hs := product_indices hn ho hg i j k l he
    have h := sidon_of_fold ho shape_profile _ _ _ _ hs (propagate ho _ _ _ _
      (by simpa only [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hj,
        ZMod.val_cast_of_lt hk, ZMod.val_cast_of_lt hl] using he))
    have inj (x y : ℕ) (hx : x < n) (hy : y < n) (e : (x : ZMod n) = ↑y) : x = y := by
      simpa only [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] using congrArg ZMod.val e
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨congrArg (gen n ^ ·) (inj _ _ hi hk h1),
        congrArg (gen n ^ ·) (inj _ _ hj hl h2)⟩
    · exact Or.inr ⟨congrArg (gen n ^ ·) (inj _ _ hi hl h1),
        congrArg (gen n ^ ·) (inj _ _ hj hk h2)⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · rw [mul_comm]

omit [NeZero n] in
/-- The two-row nonzero minor, valid without primitive-order or
distinct-conductor hypotheses. This is a statement over the complex numbers. -/
theorem minor_ne_zero (hn : 3 ≤ n) (ho : Odd n) {x y s : ℂ}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (hs : s ^ n = 1) (hxy : x ≠ y) (hs1 : s ≠ 1) :
    aeval x (Yamamura.truncatedLog n) * aeval (y / s) (Yamamura.truncatedLog n) -
      aeval y (Yamamura.truncatedLog n) * aeval (x / s) (Yamamura.truncatedLog n) ≠ 0 := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : n ≠ 0)] at hx
    exact zero_ne_one hx
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : n ≠ 0)] at hs
    exact zero_ne_one hs
  intro he
  rcases (harmonic_sidon hn ho hx (show (y/s)^n = 1 by rw [div_pow, hy, hs, div_one]) hy
    (show (x/s)^n = 1 by rw [div_pow, hx, hs, div_one])).mp (sub_eq_zero.mp he) with h | h
  · exact hxy h.1
  · exact hs1 (mul_left_cancel₀ hx0 (show x * s = x * 1 by
      rw [mul_one]; exact ((div_eq_iff hs0).mp h.1.symm).symm))

end
end Yamamura.Research.HarmonicSidon

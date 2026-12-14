module

public import Yamamura.Research.CubicReduction
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.RealDeriv

/-! # Transport from the complex explicit-formula convention

The three predicates `ZetaIdentity`, `PrimitiveIdentity` and `ArchIdentity`
remain assumptions here. The first two are the literature forms in Zeta23
(commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b, Apache-2.0), with the
concrete zero sets and multiplicities expanded. No Zeta23 proof is imported.
-/

@[expose] public section
noncomputable section

namespace Yamamura.Research.WeilNormalization

open Real MeasureTheory CubicTest

abbrev SourceZeros (F : ℂ → ℂ) := {s : ℂ // F s = 0 ∧ 0 < s.re ∧ s.re < 1}

def ft (k : ℝ → ℂ) (z : ℂ) :=
  ∫ x : ℝ, k x * Complex.exp (Complex.I * z * (x:ℂ))

def summand (F : ℂ → ℂ) (k : ℝ → ℂ) (s : SourceZeros F) :=
  ((analyticOrderAt F s.val).toNat : ℂ) * ft k ((s.val - 1/2) / Complex.I)

def term (n : ℕ) : ℂ := (↑(ArithmeticFunction.vonMangoldt n / √n) : ℂ)

def digammaLine (r : ℝ) : ℝ :=
  (Complex.digamma (1/4 + Complex.I * r / 2)).re

def zetaRhs (k : ℝ → ℂ) : ℂ :=
  ft k (Complex.I/2) + ft k (-Complex.I/2) -
    ∑' n : ℕ, term n * (k (log n) + k (-log n)) +
    (1/(2*π):ℂ) * ∫ r : ℝ, ft k r * ((digammaLine r - log π : ℝ) : ℂ)

open Classical in
def primitiveRhs {d : ℕ} (χ : DirichletCharacter ℂ d) (k : ℝ → ℂ) : ℂ :=
  -∑' n : ℕ, term n * (χ (n : ZMod d) * k (log n) +
    (starRingEnd ℂ) (χ (n : ZMod d)) * k (-log n)) +
  (1/(2*π):ℂ) * ∫ r : ℝ, ft k r *
    ((((Complex.digamma (1/4 + ((if χ.Even then 0 else 1 : ℕ) : ℂ)/2 +
      Complex.I*r/2)).re + log (d/π) : ℝ)) : ℂ)

def ComplexIdentity (F : ℂ → ℂ) (R : (ℝ → ℂ) → ℂ) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (summand F k) ∧ (∑' s, summand F k s) = R k

def ZetaIdentity := ComplexIdentity riemannZeta zetaRhs

def PrimitiveIdentity : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), 1 < d → χ.IsPrimitive →
    ComplexIdentity (DirichletCharacter.LFunction χ) (primitiveRhs χ)

def lift (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

def arch (c : ℝ) (f : ℝ → ℝ) :=
  ((1/(2*π):ℂ) * ∫ r : ℝ, ft (lift f) r * (↑(digammaLine r + c) : ℂ)).re

/-- The Fourier-to-physical-space conversion of the archimedean term. -/
def ArchIdentity : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → Function.Even f →
    ∀ c : ℝ, arch c f = c * f 0 + archTerm f

theorem ft_eq (f : ℝ → ℝ) (z : ℂ) :
    ft (lift f) z = laplace f (Complex.I*z) := by
  unfold ft laplace lift
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem ft_zero_argument (f : ℝ → ℝ) (s : ℂ) :
    ft (lift f) ((s - 1/2)/Complex.I) = laplace f (s - 1/2) := by
  rw [ft_eq, mul_div_cancel₀ _ Complex.I_ne_zero]

theorem laplace_even {f : ℝ → ℝ} (hf : Function.Even f) (z : ℂ) :
    laplace f (-z) = laplace f z := by
  unfold laplace
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with x
  rw [hf x, Complex.ofReal_neg, mul_neg, neg_mul]

theorem poles {f : ℝ → ℝ} (hf : Function.Even f) :
    ft (lift f) (Complex.I/2) + ft (lift f) (-Complex.I/2) =
      2 * laplace f (1/2) := by
  rw [ft_eq, ft_eq, ← mul_div_assoc, ← mul_div_assoc, mul_neg, Complex.I_mul_I,
    neg_neg, neg_div, laplace_even hf, two_mul]

/-- The source uses zero-first conjunction order. The target uses strip-first. -/
def zerosEquiv {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) :
    Zero χ ≃ SourceZeros (DirichletCharacter.LFunction χ) where
  toFun z := ⟨z.val, z.property.2.2, z.property.1, z.property.2.1⟩
  invFun z := ⟨z.val, z.property.2.1, z.property.2.2, z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem re_summand {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (f : ℝ → ℝ) (z : Zero χ) :
    (summand (DirichletCharacter.LFunction χ) (lift f) (zerosEquiv χ z)).re =
      zeroTerm χ f z := by
  rw [summand, ft_zero_argument, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  rfl

theorem real_zeros {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {R : (ℝ → ℂ) → ℂ} (hi : ComplexIdentity (DirichletCharacter.LFunction χ) R)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    HasSum (zeroTerm χ f) (R (lift f)).re := by
  obtain ⟨hs, he⟩ := hi (lift f) (Complex.ofRealCLM.contDiff.comp hf)
    (hc.comp_left Complex.ofReal_zero)
  have h := (zerosEquiv χ).hasSum_iff.mpr (Complex.hasSum_re (he ▸ hs.hasSum :
    HasSum (summand (DirichletCharacter.LFunction χ) (lift f)) (R (lift f))))
  convert h using 1
  funext z
  exact (re_summand χ f z).symm

private theorem twisted_term {d : ℕ} (χ : DirichletCharacter ℂ d)
    {f : ℝ → ℝ} (hf : Function.Even f) (n : ℕ) :
    term n * (χ (n:ZMod d) * lift f (log n) +
      (starRingEnd ℂ) (χ (n:ZMod d)) * lift f (-log n)) =
    ((2 * ((χ (n:ZMod d)).re * ArithmeticFunction.vonMangoldt n / √(n:ℝ) * f (log n)) : ℝ) : ℂ) := by
  unfold term lift
  rw [hf (log n), ← add_mul, Complex.add_conj]
  push_cast
  ring

theorem primitive_re {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.Even) {f : ℝ → ℝ} (hf : Function.Even f) :
    (primitiveRhs χ (lift f)).re = arch (log d - log π) f - primeSum χ f := by
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold primitiveRhs
  simp only [ite_eq_left hχ, Nat.cast_zero, zero_div, add_zero, log_div hd pi_ne_zero,
    twisted_term χ hf, ← Complex.ofReal_tsum, tsum_mul_left, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re]
  unfold arch digammaLine primeSum
  ring

theorem zeta_re (χ : DirichletCharacter ℂ 1) {f : ℝ → ℝ} (hf : Function.Even f) :
    (zetaRhs (lift f)).re =
      2 * (laplace f (1/2)).re + arch (log 1 - log π) f - primeSum χ f := by
  have hχ (n : ℕ) : χ (n : ZMod 1) = 1 := by rw [Subsingleton.elim (n:ZMod 1) 1, map_one]
  have ht (n : ℕ) :
      term n * (lift f (log n) + lift f (-log n)) =
      ((2 * ((χ (n:ZMod 1)).re * ArithmeticFunction.vonMangoldt n /
        √(n:ℝ) * f (log n)) : ℝ) : ℂ) := by
    simpa only [hχ, map_one, one_mul] using twisted_term χ hf n
  unfold zetaRhs arch primeSum
  rw [poles hf, log_one, zero_sub]
  have hp : (2 * laplace f (1/2)).re = 2 * (laplace f (1/2)).re := by
    rw [two_mul,Complex.add_re,two_mul]
  simp only [ht, ← Complex.ofReal_tsum, tsum_mul_left, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, hp, ← sub_eq_add_neg]
  ring

theorem compactWeil_of_complex (hz : ZetaIdentity) (hp : PrimitiveIdentity)
    (ha : ArchIdentity) : CompactWeil := by
  intro d _ χ hprim _ he f hf hc hev
  have hh := ha f hf hc hev (log d - log π)
  by_cases hd : d = 1
  · subst d
    have hi : ComplexIdentity (DirichletCharacter.LFunction χ) zetaRhs := by
      rw [DirichletCharacter.LFunction_modOne_eq]
      exact hz
    have h := real_zeros χ hi hf hc
    rw [zeta_re χ hev] at h
    rw [rhs, ite_eq_left rfl, Nat.cast_one] at *
    rw [hh, ← add_assoc] at h
    exact h
  · have hi := hp d χ (by have := NeZero.ne d; omega) hprim
    have h := real_zeros χ hi hf hc
    rw [primitive_re χ he hev, hh] at h
    rw [rhs, ite_eq_right hd, zero_add]
    exact h

end Yamamura.Research.WeilNormalization
end

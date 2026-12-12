module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.FrobeniusSubstitutionInput

open Polynomial

/-- Evaluation through composition: `P(Q(x))` evaluates inside out, the
resultant-substitution input. -/
public theorem eval_comp_input {R : Type*} [CommRing R] (P Q : R[X]) (x : R) :
    eval x (P.comp Q) = eval (eval x Q) P :=
  eval_comp

/-- Frobenius substitution specialization: substituting `X^p` evaluates `P`
at the Frobenius image `x^p`. -/
public theorem eval_comp_pow_input {R : Type*} [CommRing R] (P : R[X]) (p : ℕ) (x : R) :
    eval x (P.comp (X ^ p)) = eval (x ^ p) P := by
  rw [eval_comp_input, eval_pow, eval_X]

/-- Coefficientwise congruence transport: pointwise-equal summands give equal
finite sums, the harmonic prefix congruence input. -/
public theorem sum_congr_input {ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    {f g : ι → M} (h : ∀ i ∈ s, f i = g i) :
    ∑ i ∈ s, f i = ∑ i ∈ s, g i :=
  Finset.sum_congr rfl h

/-- Mod-`m` evaluation transport: if two polynomials agree coefficientwise in
`ZMod m`, all evaluations agree — the coefficientwise prefix congruence. -/
public theorem eval_congr_of_coeff_congr {m : ℕ} {P Q : (ZMod m)[X]}
    (h : ∀ i : ℕ, P.coeff i = Q.coeff i) (x : ZMod m) :
    P.eval x = Q.eval x := by
  have hpq : P = Q := by
    ext i
    exact h i
  rw [hpq]

end Yamamura.Research.FrobeniusSubstitutionInput

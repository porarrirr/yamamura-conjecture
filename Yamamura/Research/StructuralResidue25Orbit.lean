module

public import Yamamura.Research.StructuralResidue25FrobG
public import Yamamura.Research.StructuralResidue25FrobH
public import Yamamura.Research.StructuralResidue25
import all Yamamura.Research.StructuralResidue25
public import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial
namespace Yamamura.Research.Residue25

set_option maxRecDepth 5000

local instance : Fact (Nat.Prime 751) := ⟨by decide +kernel⟩

private theorem aeval_pow_fixed_of_dvd {L : Type*} [Field L] [Algebra F L]
    {g : F[X]} {d : ℕ} (h : g ∣ (X : F[X])^(751^d) - X)
    (a : L) (ha : aeval a g = 0) : a^(751^d) = a := by
  obtain ⟨q,hq⟩ := h
  have hv := congrArg (aeval a) hq
  simpa only [map_sub, map_mul, map_pow, aeval_X, ha, zero_mul, sub_eq_zero] using hv

private theorem algEquiv_pow_mul_apply_of_fixed {L : Type*} [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (a : L) (d : ℕ) (h : (σ^d) a = a) (k : ℕ) :
    (σ^(d*k)) a = a := by
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]

/-- Both nonlinear factors in the degree-25 reduction have geometric roots
fixed by the 85th power of every finite residue-field automorphism. -/
theorem complement_fixed_pow85
    {L : Type*} [Field L] [Algebra F L] [Finite L]
    (σ : L ≃ₐ[F] L) (a : L)
    (ha : aeval a (ofCoeffList gs) = 0 ∨ aeval a (ofCoeffList hs) = 0) :
    (σ^85) a = a := by
  rcases ha with hg | hh
  · have hx := aeval_pow_fixed_of_dvd frobeniusDivisibilityG a hg
    have hz : a ^ (Nat.card F ^ 5) = a := by simpa only [Nat.card_zmod] using hx
    have hy := algEquiv_pow_fixed_of_frob_fixed F 751 σ a 5 hz
    exact algEquiv_pow_mul_apply_of_fixed σ a 5 hy 17
  · have hx := aeval_pow_fixed_of_dvd frobeniusDivisibilityH a hh
    have hz : a ^ (Nat.card F ^ 17) = a := by simpa only [Nat.card_zmod] using hx
    have hy := algEquiv_pow_fixed_of_frob_fixed F 751 σ a 17 hz
    exact algEquiv_pow_mul_apply_of_fixed σ a 17 hy 5

private def evalList (x : F) : List F → F
  | [] => 0
  | a::r => a + x * evalList x r

private theorem eval_coeffs (x : F) (r : List F) :
    (ofCoeffList r).eval x = evalList x r := by
  induction r with
  | nil => simp [ofCoeffList_nil, evalList]
  | cons c r ih =>
    simp [ofCoeffList_cons, eval_add, eval_mul, ih, evalList]

private theorem frobeniusPolynomial_separable {d : ℕ} (hd : d ≠ 0) :
    ((X : F[X])^(751^d) - X).Separable := by
  have hcast : (((751 : ℕ)^d : ℕ) : F) = 0 := by
    rw [Nat.cast_pow, ZMod.natCast_self, zero_pow hd]
  rw [separable_def, derivative_sub, derivative_X_pow, hcast, C_0, zero_mul,
    derivative_X, zero_sub]
  refine ⟨0, -1, ?_⟩
  simp

theorem nonlinear_separable : (ofCoeffList gs * ofCoeffList hs).Separable := by
  have hg := (frobeniusPolynomial_separable (d := 5) (by decide)).of_dvd frobeniusDivisibilityG
  have hh := (frobeniusPolynomial_separable (d := 17) (by decide)).of_dvd frobeniusDivisibilityH
  exact hg.mul hh specCoprime

private theorem coprime_linear_of_eval_nonzero
    (a : F) (g : F[X]) (h : g.eval a ≠ 0) : IsCoprime (X - C a) g := by
  refine ((irreducible_X_sub_C a).isCoprime_or_dvd g).resolve_right ?_
  intro hg
  exact h (dvd_iff_isRoot.mp hg)

theorem complement_separable :
    (((X : F[X]) - C 261) * (ofCoeffList gs * ofCoeffList hs)).Separable := by
  have hg : (ofCoeffList gs).eval 261 ≠ 0 := by rw [eval_coeffs]; decide +kernel
  have hh : (ofCoeffList hs).eval 261 ≠ 0 := by rw [eval_coeffs]; decide +kernel
  exact separable_X_sub_C.mul nonlinear_separable
    ((coprime_linear_of_eval_nonzero 261 _ hg).mul_right (coprime_linear_of_eval_nonzero 261 _ hh))

theorem complement_eval80_nonzero :
    (((X : F[X]) - C 261) * (ofCoeffList gs * ofCoeffList hs)).eval 80 ≠ 0 := by
  rw [eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_coeffs, eval_coeffs]
  decide +kernel

theorem all_complement_fixed_pow85
    {L : Type*} [Field L] [Algebra F L] [Finite L]
    (σ : L ≃ₐ[F] L) (a : L)
    (ha : aeval a (((X : F[X]) - C 261) * (ofCoeffList gs * ofCoeffList hs)) = 0) :
    (σ^85) a = a := by
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at ha
  rcases ha with h | h
  · rw [h, AlgEquiv.commutes]
  · exact complement_fixed_pow85 σ a h

theorem residue25_factor_geometry :
    ofCoeffList res25 =
      C (-30 : F) * (((X : F[X]) - C 80)^2 *
        (((X : F[X]) - C 261) * (ofCoeffList gs * ofCoeffList hs))) := by
  have hc : ofCoeffList ([721] : List F) = C (-30 : F) := by
    have h : (721 : F) = -30 := by decide +kernel
    simpa only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero] using congrArg C h
  have hl : ofCoeffList ([490,1] : List F) = (X : F[X]) - C 261 := by
    have h : (490 : F) = -261 := by decide +kernel
    simp only [ofCoeffList_cons, ofCoeffList_nil, h, C_neg, C_1, mul_zero, add_zero, mul_one]
    rw [sub_eq_add_neg, add_comm]
  have hq : ofCoeffList ([80^2,-160,1] : List F) = ((X : F[X])-C 80)^2 := by
    have h : (-160 : F) = -(2*80) := by decide +kernel
    simp only [ofCoeffList_cons, ofCoeffList_nil, h, map_pow, map_neg, map_mul, map_ofNat,
      C_1, mul_zero, add_zero, mul_one]
    ring
  rw [specFactor, hc, hl, hq]
  ac_rfl

/-- In every geometric residue extension, 80 has multiplicity two
and every other residue root has multiplicity at most one. -/
theorem residue25_root_multiplicities
    {L : Type*} [Field L] [Algebra F L] :
    let p := (ofCoeffList res25).map (algebraMap F L)
    let a := algebraMap F L 80
    p.rootMultiplicity a = 2 ∧ ∀ x, x ≠ a → p.rootMultiplicity x ≤ 1 := by
  dsimp
  let φ := algebraMap F L
  let a : L := φ 80
  let r : F[X] := ((X : F[X]) - C 261) * (ofCoeffList gs * ofCoeffList hs)
  have hsep : (r.map φ).Separable := complement_separable.map
  have hconst : φ (-30) ≠ 0 := (_root_.map_ne_zero φ).2 (by decide +kernel)
  have hshape : (ofCoeffList res25).map φ =
      C (φ (-30)) * (((X : L[X]) - C a)^2 * r.map φ) := by
    rw [residue25_factor_geometry]
    simp only [a, r, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      map_C, map_X]
  change ((ofCoeffList res25).map φ).rootMultiplicity a = 2 ∧
    ∀ x, x ≠ a → ((ofCoeffList res25).map φ).rootMultiplicity x ≤ 1
  rw [hshape]
  constructor
  · rw [rootMultiplicity_C_mul hconst, mul_comm,
      rootMultiplicity_mul_X_sub_C_pow hsep.ne_zero]
    have he : ¬ (r.map φ).IsRoot a := by
      change (r.map φ).eval (φ 80) ≠ 0
      rw [eval_map_apply]
      exact (_root_.map_ne_zero φ).2 complement_eval80_nonzero
    rw [rootMultiplicity_eq_zero he, zero_add]
  · intro x hx
    rw [rootMultiplicity_C_mul hconst,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hsep.ne_zero)]
    have hn : ¬ (((X : L[X]) - C a)^2).IsRoot x := by
      simpa only [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C,
        pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero] using hx
    rw [rootMultiplicity_eq_zero hn, zero_add]
    exact rootMultiplicity_le_one_of_separable hsep x

end Yamamura.Research.Residue25

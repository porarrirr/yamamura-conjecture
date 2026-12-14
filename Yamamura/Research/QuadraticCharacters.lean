module

public import Yamamura.Research.EffectiveGrhNonsquare
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import all Yamamura.Research.EffectiveGrhNonsquare
import Mathlib.Tactic.LinearCombination

/-! # Explicit quadratic characters for the #252 prime sum

This extends the character construction of #223 (0b0da0b20e39172613108e07e35e0c6069467a98)
to the exact Kronecker normalization of #252. The explicit estimates are not proved. -/

@[expose] public section

namespace Yamamura.Research.QuadraticCharacters

open scoped LSeries.notation ArithmeticFunction
open EffectiveGrhNonsquare

/-- Quadratic reciprocity at every integer, including two and ramified primes. -/
theorem kronecker_eq_jacobi {d : ℕ} (hd : 1 < d) (h4 : d % 4 = 1) (m : ℕ) :
    kroneckerQuad d m = jacobiSym (m : ℤ) d := by
  by_cases hm : m = 0
  · rw [hm, kroneckerQuad, ite_eq_left rfl, Nat.cast_zero, jacobiSym.zero_left hd]
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have hodd : Odd (m / 2 ^ m.factorization 2) :=
    Nat.not_even_iff_odd.mp (by
      rw [even_iff_two_dvd]
      exact Nat.not_dvd_ordCompl Nat.prime_two hm)
  have htwo : jacobiSym 2 d = if d % 8 = 1 then 1 else -1 := by
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rw [kroneckerQuad, ite_eq_right hm]
  dsimp only
  rw [jacobiSym.quadratic_reciprocity_one_mod_four h4 hodd,
    ← htwo, ← jacobiSym.pow_left, ← jacobiSym.mul_left]
  have h : ((2 : ℤ)^m.factorization 2) * ((m / 2 ^ m.factorization 2 : ℕ) : ℤ) = m := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self m 2
  rw [h]


/-- The positive-discriminant normalization of the Jacobi character. At odd
primes reciprocity supplies the compatibility used in the effective consumer.
At two this construction uses the genuine supplementary value `(2/d)`. -/
noncomputable def jacobiCharacter (d : ℕ) (hd : 1 < d) : DirichletCharacter ℂ d where
  toFun a := (jacobiSym (a.val : ℤ) d : ℂ)
  map_one' := by
    rw [ZMod.val_one'' (by omega : d ≠ 1), Nat.cast_one, jacobiSym.one_left, Int.cast_one]
  map_mul' a b := by
    rw [ZMod.val_mul, Int.natCast_mod, ← jacobiSym.mod_left, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' a ha := by
    have : NeZero d := ⟨by omega⟩
    have ha' : ¬ a.val.Coprime d := by
      intro h
      apply ha
      rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
      exact h
    have hz : jacobiSym (a.val : ℤ) d = 0 := by
      apply jacobiSym.eq_zero_iff.mpr
      exact ⟨by omega, by rwa [Int.gcd_natCast_natCast]⟩
    rw [hz, Int.cast_zero]

theorem jacobiCharacter_natCast (d : ℕ) (hd : 1 < d) (k : ℕ) :
    jacobiCharacter d hd (k : ZMod d) = (jacobiSym (k:ℤ) d : ℂ) := by
  change (jacobiSym (((k : ZMod d).val : ℕ) : ℤ) d : ℂ) = _
  rw [ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]

/-- The coefficients of the quadratic rational-prime sum. -/
noncomputable def quadraticCoefficients (d : ℕ) (hd : 1 < d) : ℕ → ℂ :=
  ↗ArithmeticFunction.vonMangoldt + ↗(jacobiCharacter d hd) * ↗ArithmeticFunction.vonMangoldt

theorem psiQuad_ofReal_eq_sum (d : ℕ) (hd : 1 < d) (h4 : d % 4 = 1) (x : ℝ) :
    (psiQuad d x : ℂ) = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, quadraticCoefficients d hd k := by
  unfold psiQuad
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [quadraticCoefficients, Pi.add_apply, Pi.mul_apply, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_one, jacobiCharacter_natCast,
    kronecker_eq_jacobi hd h4]
  ring

/-- In the absolute-convergence half-plane, the weighted series has exactly
the logarithmic-derivative terms needed by the quadratic prime-sum estimate.
This is not an analytic continuation or an effective error estimate. -/
theorem quadraticCoefficients_LSeries (d : ℕ) (hd : 1 < d) (z : ℂ) (hz : 1 < z.re) :
    L (quadraticCoefficients d hd) z =
      - deriv riemannZeta z / riemannZeta z -
        deriv (L ↗(jacobiCharacter d hd)) z / L ↗(jacobiCharacter d hd) z := by
  unfold quadraticCoefficients
  rw [LSeries_add (ArithmeticFunction.LSeriesSummable_vonMangoldt hz)
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hz),
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq _ hz]
  ring

/-- At every prime divisor of a positive odd squarefree modulus, deleting
that prime destroys the character. The witness is constructed in the prime
field, with the other modulus fixed to one. -/
theorem jacobiCharacter_not_factor_prime_deleted {d p q : ℕ} (hd : 1 < d)
    (hs : Squarefree d) (hod : Odd d) (hp : p.Prime) (hf : d = p*q) :
    ¬ (jacobiCharacter d hd).FactorsThrough q := by
  intro hfac
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hf
    obtain ⟨w,hw⟩ := hod
    omega
  have hq : 0 < q := by
    by_contra! h
    have h0 : q=0 := by omega
    rw [h0,mul_zero] at hf
    omega
  have hpq : ¬ p ∣ q := by
    intro hdiv
    have h := (Nat.squarefree_iff_prime_squarefree.mp hs) p hp
    apply h
    rw [hf]
    exact mul_dvd_mul_left _ hdiv
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact hp2)
  have hq0 : (q : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  let t := ((z-1)/(q:ZMod p)).val
  let k := q*t+1
  have hk : (k : ZMod p)=z := by
    dsimp [k,t]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val,
      mul_comm, div_mul_cancel₀ _ hq0, sub_add_cancel]
  have hjp : jacobiSym (k : ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa only [Int.cast_natCast, hk] using hz
  have hjq : jacobiSym (k : ℤ) q = 1 := by
    have hk1 : k%q = 1%q := by simp [k, Nat.add_mod]
    rw [jacobiSym.mod_left (k:ℤ) q, ← Int.natCast_mod, hk1, Int.natCast_mod,
      Nat.cast_one, ← jacobiSym.mod_left, jacobiSym.one_left]
  have hj : jacobiSym (k : ℤ) d = -1 := by
    rw [hf, jacobiSym.mul_right' _ hp.ne_zero (by omega), hjp, hjq, mul_one]
  have hkc : IsCoprime (k:ℤ) d := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    by_contra hn
    have h0 : jacobiSym (k:ℤ) d = 0 := jacobiSym.eq_zero_iff.mpr ⟨by omega, hn⟩
    omega
  rcases hfac with ⟨hqd, χ, hχ⟩
  have hh : (k:ZMod q)=1 := by
    simp [k]
  have he := congrArg (fun χ' : DirichletCharacter ℂ d => χ' (k : ZMod d)) hχ
  change jacobiCharacter d hd (k:ZMod d) =
      (DirichletCharacter.changeLevel hqd χ) (k:ZMod d) at he
  rw [jacobiCharacter_natCast, hj, Int.cast_neg, Int.cast_one] at he
  have he' := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ:=χ) hqd hkc
  simp only [Int.cast_natCast] at he'
  rw [he', hh, map_one] at he
  norm_num at he

/-- Squarefree odd Jacobi moduli give primitive characters in Mathlib's
conductor sense. No equality with a number field's zeta function is assumed. -/
theorem jacobiCharacter_isPrimitive {d : ℕ} (hd : 1 < d) (hs : Squarefree d) (ho : Odd d) :
    (jacobiCharacter d hd).IsPrimitive := by
  let χ := jacobiCharacter d hd
  let c := χ.conductor
  have : NeZero d := ⟨by omega⟩
  have hc : c ∣ d := DirichletCharacter.conductor_dvd_level χ
  change c = d
  by_contra hne
  obtain ⟨m,hm⟩ := hc
  have hm1 : m ≠ 1 := by
    intro h
    apply hne
    rw [h,mul_one] at hm
    exact hm.symm
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨t,ht⟩ := hpd
  have hf : d = p*(c*t) := by rw [hm, ht]; ring
  have hcFac : χ.FactorsThrough c := DirichletCharacter.factorsThrough_conductor χ
  have hc' : c ∣ c*t := dvd_mul_right _ _
  have hd' : c*t ∣ d := hf ▸ dvd_mul_left _ _
  exact jacobiCharacter_not_factor_prime_deleted hd hs ho hp hf
    (DirichletCharacter.FactorsThrough.mono χ hcFac hc' hd')

theorem jacobiCharacter_isQuadratic {d : ℕ} (hd : 1 < d) :
    (jacobiCharacter d hd).IsQuadratic := by
  intro a
  change (jacobiSym (a.val : ℤ) d : ℂ) = 0 ∨
    (jacobiSym (a.val : ℤ) d : ℂ) = 1 ∨ (jacobiSym (a.val : ℤ) d : ℂ) = -1
  rcases jacobiSym.trichotomy (a.val : ℤ) d with h|h|h <;> simp [h]

theorem jacobiCharacter_even {d : ℕ} (hd : 1 < d) (h4 : d % 4 = 1) :
    (jacobiCharacter d hd).Even := by
  let _ : NeZero d := ⟨by omega⟩
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have h : (((-1 : ZMod d).val : ℕ) : ℤ) = (-1 : ℤ) % d := by
    simpa using (ZMod.val_intCast (n := d) (-1 : ℤ))
  change (jacobiSym (((-1 : ZMod d).val : ℕ) : ℤ) d : ℂ) = 1
  rw [h, ← jacobiSym.mod_left, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_one_mod_four h4, Int.cast_one]

theorem jacobiCharacter_ne_one {d : ℕ} (hd : 1 < d) (hs : Squarefree d) (ho : Odd d) :
    jacobiCharacter d hd ≠ 1 := by
  let _ : NeZero d := ⟨by omega⟩
  intro h
  have hprim : (jacobiCharacter d hd).conductor = d := jacobiCharacter_isPrimitive hd hs ho
  rw [h, DirichletCharacter.conductor_one] at hprim
  omega

/-- The actual product, not a claim about the Dedekind zeta of an unspecified field. -/
noncomputable def zetaProduct {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ) :=
  riemannZeta s * DirichletCharacter.LFunction χ s

theorem LSeries_eq_neg_logDeriv {d : ℕ} [NeZero d] (hd : 1 < d) (s : ℂ) (hs : 1 < s.re) :
    L (quadraticCoefficients d hd) s =
    -deriv (zetaProduct (jacobiCharacter d hd)) s / zetaProduct (jacobiCharacter d hd) s := by
  let χ := jacobiCharacter d hd
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs
  have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  rw [quadraticCoefficients_LSeries d hd s hs,
    ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  change _ = -deriv (riemannZeta * DirichletCharacter.LFunction χ) s /
    (riemannZeta s * DirichletCharacter.LFunction χ s)
  rw [deriv_mul (differentiableAt_riemannZeta hne)
    (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hne))]
  field_simp
  ring

/-- Argument shape of #258 DirichletLZerosOnLine. Applies also to modulus one. -/
def ZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem zeros_zetaProduct (h : ZerosOnLine) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (s : ℂ) (hl : 0 < s.re) (hu : s.re < 1)
    (hz : zetaProduct χ s = 0) : s.re = 1 / 2 := by
  rcases mul_eq_zero.mp hz with hζ|hL
  · exact h 1 1 s hl hu (by rwa [DirichletCharacter.LFunction_modOne_eq])
  exact h d χ s hl hu hL


/-- The remaining explicit inequality phrased directly for ζ(s)L(s,χ).
This is an estimate, not an axiom and not a consequence supplied by the
zero-location argument alone. -/
def ProductEstimate : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 < d → Squarefree d → d % 4 = 1 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.IsQuadratic → χ.Even → χ ≠ 1 →
    (∀ s : ℂ, 0 < s.re → s.re < 1 → zetaProduct χ s = 0 → s.re = 1/2) →
    ∀ x : ℝ, 100 ≤ x →
    |(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊,
       (1 + (χ (k : ZMod d)).re) * ArithmeticFunction.vonMangoldt k) - x| ≤
      Real.sqrt x * ((Real.log x / (2 * Real.pi) + 2) * Real.log d +
        ((Real.log x)^2 / (8 * Real.pi) + 2) * 2)

theorem grenieMolteni_of_product (hz : ZerosOnLine) (hE : ProductEstimate) :
    GrenieMolteniQuadBound := by
  intro d hs hd h4 x hx
  let _ : NeZero d := ⟨by omega⟩
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have h := hE d hd hs h4 (jacobiCharacter d hd)
    (jacobiCharacter_isPrimitive hd hs ho) (jacobiCharacter_isQuadratic hd)
    (jacobiCharacter_even hd h4) (jacobiCharacter_ne_one hd hs ho)
    (zeros_zetaProduct hz _) x hx
  simpa only [psiQuad, kronecker_eq_jacobi hd h4, jacobiCharacter_natCast,
    Complex.intCast_re] using h

end Yamamura.Research.QuadraticCharacters

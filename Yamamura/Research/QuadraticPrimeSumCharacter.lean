module

public import Yamamura.Research.EffectiveQuadraticConsumer
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Tactic.LinearCombination

/-! The actual Dirichlet character underlying the quadratic prime sum. -/

@[expose] public section

namespace Yamamura.Research.EffectiveQuadraticConsumer

open scoped LSeries.notation ArithmeticFunction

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

theorem quadPsi_ofReal_eq_sum (d : ℕ) (hd : 1 < d) (x : ℝ) :
    (quadPsi d x : ℂ) = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, quadraticCoefficients d hd k := by
  unfold quadPsi
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [quadraticCoefficients, Pi.add_apply, Pi.mul_apply, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_one, jacobiCharacter_natCast]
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

end Yamamura.Research.EffectiveQuadraticConsumer

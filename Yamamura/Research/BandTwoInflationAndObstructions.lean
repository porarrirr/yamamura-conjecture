module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic

/-!
# Band-2 Prime-Power Inflation, Zero-Witness Primes, and Prime-Square Order Obstruction

Standalone Lean 4.36 proof candidate accompanying
`research/strategies/band2-obstructions-inflation-and-collision-immunity.md`.

**Verification status**: Kernel-checked locally with Lean v4.36.0.
No changes to `Yamamura/Target.lean`, `Yamamura/Result.lean`, or `research/proof_graph.json`.
-/

@[expose] public section

namespace Yamamura.Research.BandTwoInflationAndObstructions

/-- Fermat iteration on base 2: for any prime `p` and any `k : ℕ`, `2 ^ (p ^ (2 * k)) = 2`
in `ZMod p`. -/
theorem two_pow_prime_pow_even_zmod (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((2 : ZMod p) ^ (p ^ (2 * k))) = 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : p ^ (2 * (k + 1)) = p ^ (2 * k) * p * p := by
      rw [mul_add, mul_one, pow_add, pow_two, mul_assoc]
    rw [hpow, pow_mul, pow_mul, ih, ZMod.pow_card, ZMod.pow_card]

/-- Band-2 prime-power inflation: if `p ≥ 5` is a Band-2 witness for `s₀ ^ 2` at exponent `e`,
then `p` remains a Band-2 witness for `(s₀ * p ^ k) ^ 2` at exponent `e + 2 * k` for every `k`. -/
theorem bandTwo_witness_inflation (p s₀ e k : ℕ) [Fact p.Prime]
    (hlo : 2 * p ^ e ≤ s₀ ^ 2)
    (hhi : s₀ ^ 2 < 3 * p ^ e)
    (hwit : ¬ IsSquare ((3 * (2 ^ (s₀ ^ 2) + 1) : ℕ) : ZMod p)) :
    2 * p ^ (e + 2 * k) ≤ (s₀ * p ^ k) ^ 2 ∧
    (s₀ * p ^ k) ^ 2 < 3 * p ^ (e + 2 * k) ∧
    ¬ IsSquare ((3 * (2 ^ ((s₀ * p ^ k) ^ 2) + 1) : ℕ) : ZMod p) := by
  have hsq : (s₀ * p ^ k) ^ 2 = s₀ ^ 2 * p ^ (2 * k) := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
  have hpe : p ^ (e + 2 * k) = p ^ e * p ^ (2 * k) := pow_add p e (2 * k)
  have hpos : 0 < p ^ (2 * k) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq, hpe, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hlo
  · rw [hsq, hpe, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hhi hpos
  · have hcast :
        ((3 * (2 ^ ((s₀ * p ^ k) ^ 2) + 1) : ℕ) : ZMod p) =
        ((3 * (2 ^ (s₀ ^ 2) + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hsq, mul_comm (s₀ ^ 2) (p ^ (2 * k)), pow_mul, two_pow_prime_pow_even_zmod p k]
    rw [hcast]
    exact hwit

/-- Every odd square satisfies `s ^ 2 ≡ 1 [MOD 8]`. -/
theorem odd_sq_mod_eight (s : ℕ) (hs : Odd s) : s ^ 2 % 8 = 1 := by
  rcases hs with ⟨t, rfl⟩
  have h : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  rw [h]
  rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have : 4 * ((u + u) * (u + u + 1)) + 1 = 8 * (u * (2 * u + 1)) + 1 := by ring
    omega
  · have : 4 * ((2 * u + 1) * (2 * u + 1 + 1)) + 1 = 8 * ((2 * u + 1) * (u + 1)) + 1 := by ring
    omega

/-- `p = 5` is never a Band-2 witness for any odd square `s ^ 2`. -/
theorem bandTwo_never_witness_5 (s : ℕ) (hs : Odd s) :
    IsSquare ((3 * (2 ^ (s ^ 2) + 1) : ℕ) : ZMod 5) := by
  have h8 : s ^ 2 % 8 = 1 := odd_sq_mod_eight s hs
  have h4 : s ^ 2 % 4 = 1 := by omega
  have hdiv : s ^ 2 = 4 * (s ^ 2 / 4) + 1 := by omega
  refine ⟨3, ?_⟩
  push_cast
  rw [hdiv, pow_add, pow_mul]
  have h24 : ((2 : ZMod 5) ^ 4) = 1 := by decide
  rw [h24, one_pow, one_mul, pow_one]
  decide

/-- `p = 17` is never a Band-2 witness for any odd square `s ^ 2`. -/
theorem bandTwo_never_witness_17 (s : ℕ) (hs : Odd s) :
    IsSquare ((3 * (2 ^ (s ^ 2) + 1) : ℕ) : ZMod 17) := by
  have h8 : s ^ 2 % 8 = 1 := odd_sq_mod_eight s hs
  have hdiv : s ^ 2 = 8 * (s ^ 2 / 8) + 1 := by omega
  refine ⟨3, ?_⟩
  push_cast
  rw [hdiv, pow_add, pow_mul]
  have h28 : ((2 : ZMod 17) ^ 8) = 1 := by decide
  rw [h28, one_pow, one_mul, pow_one]
  decide

/-- Core arithmetic lemma for Six-Band Cyclotomic Collision Immunity (Theorem 3):
for any prime `q ≥ 5` and any prime `p ≤ q ^ 2` with `p ≠ q`, if `q ^ 2 ∣ p ^ 2 - 1`
then we reach a contradiction. -/
theorem prime_le_sq_not_dvd_sq_sub_one (q p : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hpq : p ≠ q) (hple : p ≤ q ^ 2) :
    ¬ (q ^ 2 ∣ p ^ 2 - 1) := by
  intro hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
    ring
  rw [hfac] at hdvd
  have hcop : Nat.Coprime (q ^ 2) (p - 1) ∨ Nat.Coprime (q ^ 2) (p + 1) := by
    by_contra h
    have hn1 : ¬ Nat.Coprime (q ^ 2) (p - 1) := fun hc => h (Or.inl hc)
    have hn2 : ¬ Nat.Coprime (q ^ 2) (p + 1) := fun hc => h (Or.inr hc)
    have hq_dvd_sub : q ∣ p - 1 := by
      have h1 : ¬ Nat.Coprime q (p - 1) := fun hc => hn1 (hc.pow_left 2)
      exact (hq.coprime_iff_not_dvd).not_left.mp h1
    have hq_dvd_add : q ∣ p + 1 := by
      have h2 : ¬ Nat.Coprime q (p + 1) := fun hc => hn2 (hc.pow_left 2)
      exact (hq.coprime_iff_not_dvd).not_left.mp h2
    have hq_dvd_two : q ∣ 2 := by
      have hsub : (p + 1) - (p - 1) = 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hq_dvd_add hq_dvd_sub
    have : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd_two
    omega
  rcases hcop with hcop1 | hcop2
  · have hq2_dvd_add : q ^ 2 ∣ p + 1 := hcop1.dvd_of_dvd_mul_left hdvd
    have hge : q ^ 2 ≤ p + 1 := Nat.le_of_dvd (by omega) hq2_dvd_add
    have hcases : p = q ^ 2 - 1 ∨ p = q ^ 2 := by omega
    rcases hcases with rfl | rfl
    · have hcomp : ¬ (q ^ 2 - 1).Prime := by
        have hfact : q ^ 2 - 1 = (q - 1) * (q + 1) := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
          ring
        rw [hfact]
        exact Nat.not_prime_mul (by omega) (by omega)
      exact hcomp hp
    · have hcomp : ¬ (q ^ 2).Prime := by
        rw [pow_two]
        exact Nat.not_prime_mul (by omega) (by omega)
      exact hcomp hp
  · have hq2_dvd_sub : q ^ 2 ∣ p - 1 := hcop2.dvd_of_dvd_mul_right hdvd
    have hge : q ^ 2 ≤ p - 1 := Nat.le_of_dvd (by omega) hq2_dvd_sub
    omega

end Yamamura.Research.BandTwoInflationAndObstructions

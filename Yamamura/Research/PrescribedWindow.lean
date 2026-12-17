module

public import Yamamura.Research.OddSquareCriterion

/-! # Prescribing exactly which second-band tests detect an odd square

Each summand can change one test, since it is divisible by the other
periods. A common translation is allowed to change the root again while
preserving its square modulo every period.
-/

public section
namespace Yamamura.Research.OddSquare.PrescribedWindow

/-- A translation by N*k that preserves the whole square residue modulo N*F. -/
theorem translate {x N F k : ℕ} (hx : F ∣ x) (hk : F ∣ k * (N*k + 2)) :
    (1 + x + N*k)^2 ≡ (1 + x)^2 [MOD N*F] := by
  have hd : F ∣ k * (N*k + 2) + (2*k)*x := dvd_add hk (dvd_mul_of_dvd_right hx _)
  have he : (1 + x + N*k)^2 =
      (1 + x)^2 + N * (k * (N*k + 2) + (2*k)*x) := by ring
  rw [he]
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left N hd)).add_left ((1+x)^2)

private theorem samePower {p d a b : ℕ} (hper : (2 : ZMod p)^d = 1)
    (h : a ≡ b [MOD d]) : (2 : ZMod p)^a = 2^b := by
  rw [pow_eq_pow_mod a hper, pow_eq_pow_mod b hper, show a % d = b % d from h]

/-- The period d and the offset u may depend on the prime. The hypotheses
only require the negative sign for tests in the chosen set S. -/
theorem exactly {N F k m : ℕ} (S : Finset ℕ) (u : ℕ → ℕ)
    (hF : ∀ q ∈ S, F ∣ u q) (hk : F ∣ k * (N*k + 2))
    (hm : m ≡ 1 + (∑ q ∈ S, u q) + N*k [MOD N*F])
    {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hb : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hd : d ∣ N*F) (hper : (2 : ZMod p)^d = 1)
    (ho : ∀ q ∈ S, q ≠ p → d ∣ u q)
    (hs : p ∈ S → ¬ IsSquare (3 * (2^((1 + u p)^2) + 1) : ZMod p)) :
    Detects m p ↔ p ∈ S := by
  have ht := translate (N := N) (Finset.dvd_sum hF) hk
  have he := ((hm.pow 2).trans ht).of_dvd hd
  by_cases h : p ∈ S
  · have hdiv : d ∣ ∑ q ∈ S.erase p, u q := by
      apply Finset.dvd_sum
      intro q hq
      exact ho q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
    have hx : (1 + ∑ q ∈ S, u q) ≡ 1 + u p [MOD d] := by
      rw [← Finset.sum_erase_add _ _ h]
      simpa only [zero_add] using
        ((Nat.modEq_zero_iff_dvd.mpr hdiv).add_right (u p)).add_left 1
    exact ⟨fun _ => h, fun _ => ⟨hp, h5, hb, by
      rw [samePower hper (he.trans (hx.pow 2))]
      exact hs h⟩⟩
  · have hdiv : d ∣ ∑ q ∈ S, u q :=
      Finset.dvd_sum fun q hq => ho q hq (by rintro rfl; contradiction)
    have hx : (1 + ∑ q ∈ S, u q) ≡ 1 [MOD d] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr hdiv).add_left 1
    refine ⟨fun ht => ?_, fun h' => (h h').elim⟩
    apply False.elim
    apply ht.2.2.2
    rw [samePower hper (he.trans (hx.pow 2)), one_pow, pow_one]
    exact ⟨3, by ring⟩

end Yamamura.Research.OddSquare.PrescribedWindow

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Max

/-! # Projecting a parity relation at a label of maximal additive order

For any modulus B, a nonempty set of nonzero labels has a unitary
divisor d of B on which one of its largest orders survives with a
unique label. Every prime divisor of d already divides that order.
Thus no extra prime is ramified in the corresponding odd cyclotomic
conductor. The prime distribution and sign arguments are separate.
-/

@[expose] public section
namespace Yamamura.Research.MixedResidueSupport

/-- The additive order of j modulo B, for positive B. -/
def period (B j : ℕ) : ℕ := B / B.gcd j

variable {B j k t s : ℕ}

theorem period_iff (hB : 0 < B) : period B j ∣ t ↔ B ∣ j * t := by
  have hg := Nat.gcd_pos_of_pos_left j hB
  have hc := Nat.coprime_div_gcd_div_gcd hg
  change B / B.gcd j ∣ t ↔ _
  rw [← hc.dvd_mul_left, ← Nat.mul_dvd_mul_iff_left hg, ← Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left B j), Nat.mul_div_cancel' (Nat.gcd_dvd_right B j)]

/-- Move one common prime at a time into d, retaining its entire power. -/
theorem split_support (hB : 0 < B) (s : ℕ) :
    ∃ d c : ℕ, B = d*c ∧ d.Coprime c ∧ c.Coprime s ∧
      ∀ p : ℕ, p.Prime → p ∣ d → p ∣ s := by
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases hs : B.Coprime s
    · exact ⟨1, B, (one_mul B).symm, Nat.coprime_one_left B, hs,
        fun _ _ hp => hp.trans (one_dvd s)⟩
    obtain ⟨p, hp, ⟨a, ha⟩, hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hs
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ⟨p, ha.trans (mul_comm p a)⟩ hB
    have halt : a < B := by
      rw [ha]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt ha0
    obtain ⟨d, c, he, hdc, hcs, hd⟩ := ih a halt ha0
    refine ⟨p*d, c, by rw [ha, he, mul_assoc], (hcs.symm.coprime_dvd_left hps).mul_left hdc,
      hcs, fun q hq hqd => ?_⟩
    exact (hq.dvd_mul.mp hqd).elim (fun h => h.trans hps) (hd q hq)

/-- For a label j of largest order s in S, a unitary projection keeps
its order and makes the fibre of j in S a singleton. -/
theorem project {S : Finset ℕ} (hS : S.Nonempty)
    (hmem : ∀ j ∈ S, 0 < j ∧ j < B) :
    ∃ j ∈ S, ∃ d c : ℕ, B = d*c ∧ d.Coprime c ∧
      1 < period B j ∧ (∀ k ∈ S, period B k ≤ period B j) ∧
      (∀ p : ℕ, p.Prime → p ∣ d → p ∣ period B j) ∧
      (∀ t : ℕ, d ∣ j*t ↔ period B j ∣ t) ∧
      (∀ k ∈ S, k ≡ j [MOD d] → k = j) := by
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (period B) hS
  obtain ⟨hj0, hjB⟩ := hmem j hj
  have hB := hj0.trans hjB
  have pos (k : ℕ) : 0 < period B k :=
    Nat.pos_of_dvd_of_pos ((period_iff hB).mpr (dvd_mul_left B k)) hB
  have hs : 1 < period B j := by
    have hne : period B j ≠ 1 := by
      intro h
      have hd := (period_iff (j := j) (t := 1) hB).mp (dvd_of_eq h)
      rw [mul_one] at hd
      exact hjB.not_ge (Nat.le_of_dvd hj0 hd)
    have := pos j
    omega
  obtain ⟨d, c, he, hdc, hcs, hd⟩ := split_support hB (period B j)
  have hdB : d ∣ B := ⟨c, he⟩
  have hcB : c ∣ B := ⟨d, he.trans (mul_comm _ _)⟩
  have hcj : c ∣ j := hcs.dvd_of_dvd_mul_right
    (hcB.trans ((period_iff hB).mp (dvd_refl (period B j))))
  have hper (t : ℕ) : d ∣ j*t ↔ period B j ∣ t := by
    rw [period_iff hB]
    refine ⟨fun h => ?_, hdB.trans⟩
    rw [he]
    exact hdc.mul_dvd_of_dvd_of_dvd h (dvd_mul_of_dvd_left hcj t)
  refine ⟨j, hj, d, c, he, hdc, hs, hmax, hd, hper, ?_⟩
  intro k hk hmod
  have hkB := (period_iff hB).mp (dvd_refl (period B k))
  have ht : period B j ∣ period B k := (hper _).mp <|
    Nat.modEq_zero_iff_dvd.mp <| (hmod.symm.mul_right _).trans (hdB.trans hkB).modEq_zero_nat
  have heq := le_antisymm (hmax k hk) (Nat.le_of_dvd (pos k) ht)
  rw [heq] at hkB
  have hck := hcs.dvd_of_dvd_mul_right (hcB.trans hkB)
  have hm : k ≡ j [MOD B] := by
    rw [he]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hdc).mp
      ⟨hmod, hck.modEq_zero_nat.trans hcj.zero_modEq_nat⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hmem k hk).2, Nat.mod_eq_of_lt hjB] using hm

end Yamamura.Research.MixedResidueSupport

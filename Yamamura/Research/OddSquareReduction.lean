module

public import Yamamura.Research.OddSquareFive
public import Yamamura.Research.OddSquareWindows33
public import Yamamura.Research.OddSquareWindows35
public import Yamamura.Research.OddSquareWindows36
public import Yamamura.Research.OddSquareWindows37
import Mathlib.Tactic.IntervalCases

/-! # From the odd-square conjecture to the surviving third-quarter roots -/

public section
namespace Yamamura.Research.OddSquare

private theorem windows {k : ℕ} (hl : 3 ≤ k) (hu : k ≤ 37) : Window k := by
  interval_cases k
  · exact window3
  · exact window4
  · exact window5
  · exact window6
  · exact window7
  · exact window8
  · exact window9
  · exact window10
  · exact window11
  · exact window12
  · exact window13
  · exact window14
  · exact window15
  · exact window16
  · exact window17
  · exact window18
  · exact window19
  · exact window20
  · exact window21
  · exact window22
  · exact window23
  · exact window24
  · exact window25
  · exact window26
  · exact window27
  · exact window28
  · exact window29
  · exact window30
  · exact window31
  · exact window32
  · exact window33
  · exact window34
  · exact window35
  · exact window36
  · exact window37

/-- The upper limit is the first integer whose square reaches 6 * 2^38. -/
theorem detected {m : ℕ} (hl : 7 ≤ m) (hu : m < 1284239) (ho : m % 2 = 1)
    (hq : ThirdQuarter m) : ∃ p ≤ 10000, Detects m p := by
  let k := Nat.log 2 (m ^ 2) - 2
  change m^2 / 2^k = 6 at hq
  have hp : 0 < 2^k := by positivity
  have ha : 6 * 2^k ≤ m^2 := (Nat.le_div_iff_mul_le hp).mp hq.ge
  have hb : m^2 < 7 * 2^k := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hk : 3 ≤ k := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 by omega)
    have := Nat.pow_le_pow_left hl 2
    omega
  have hk' : k ≤ 37 := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 38 ≤ k by omega)
    have := Nat.pow_le_pow_left (show m ≤ 1284238 by omega) 2
    omega
  exact windows hk hk' m ho ha hb

theorem towers {m : ℕ} (hl : 7 ≤ m) (hu : m < 1284239) (ho : m % 2 = 1)
    (hq : ThirdQuarter m) :
    ∃ p ≤ 10000, p.Prime ∧ ∀ a : ℕ,
      ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
      Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  obtain ⟨p, hb, hp⟩ := detected hl hu ho hq
  exact ⟨p, hb, hp.1, hp.tower ho⟩

theorem nonsquare_prefix {m : ℕ} (hl : 3 ≤ m) (hu : m < 1284239) (ho : m % 2 = 1) :
    ¬ IsSquare (truncatedLog (m^2)).discr := by
  by_cases hq : ThirdQuarter m
  · have h3 : m ≠ 3 := by
      intro he
      subst m
      exact (by decide : (3:ℕ)^2 / 2^(Nat.log 2 (3^2) - 2) ≠ 6) hq
    by_cases h5 : m = 5
    · subst m
      exact five
    obtain ⟨p, _, hp⟩ := detected (by omega) hu ho hq
    exact hp.nonsquare ho
  exact outside hl ho hq

theorem symmetric_prefix {m : ℕ} (hl : 3 ≤ m) (hu : m < 1284239) (ho : m % 2 = 1) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) :=
  (galois_iff hl).mpr (nonsquare_prefix hl hu ho)

/-- This condition does not assume that the discriminant is square. -/
def Residual (m : ℕ) : Prop :=
  1284239 ≤ m ∧ m % 2 = 1 ∧ ThirdQuarter m ∧ ∀ p, ¬ Detects m p

theorem nonsquare_iff_residual :
    (∀ m : ℕ, 3 ≤ m → m % 2 = 1 → ¬ IsSquare (truncatedLog (m^2)).discr) ↔
    (∀ m : ℕ, Residual m → ¬ IsSquare (truncatedLog (m^2)).discr) := by
  constructor
  · intro h m hm
    exact h m (le_trans (by decide) hm.1) hm.2.1
  intro h m hl ho
  by_cases hu : m < 1284239
  · exact nonsquare_prefix hl hu ho
  by_cases hq : ThirdQuarter m
  · by_cases hd : ∃ p, Detects m p
    · obtain ⟨_, hp⟩ := hd
      exact hp.nonsquare ho
    exact h m ⟨by omega, ho, hq, not_exists.mp hd⟩
  exact outside hl ho hq

theorem symmetric_iff_residual :
    (∀ m : ℕ, 3 ≤ m → m % 2 = 1 →
      Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2)))) ↔
    (∀ m : ℕ, Residual m → ¬ IsSquare (truncatedLog (m^2)).discr) := by
  rw [← nonsquare_iff_residual]
  exact ⟨fun h m hm ho => (galois_iff hm).mp (h m hm ho),
    fun h m hm ho => (galois_iff hm).mpr (h m hm ho)⟩

open Polynomial

/-- The exact nonzero rational square formulation, using separability. -/
theorem galois_iff_units {m : ℕ} (hm : 3 ≤ m) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) ↔
      ¬ ∃ u : ℚˣ, (truncatedLog (m^2)).discr = (u : ℚ)^2 := by
  let f := truncatedLog (m^2)
  have hf : f.Separable := (irreducible (degree_range hm)).separable
  have hd : 0 < f.natDegree := by
    unfold f
    rw [LongPrimeLocalDegree.truncation_natDegree (by positivity)]
    positivity
  have h0 : f.discr ≠ 0 := by
    intro hz
    have hr : f.resultant f.derivative = 0 := by
      rw [Polynomial.natDegree_derivative, resultant_deriv (natDegree_pos_iff_degree_pos.mp hd),
        hz, mul_zero]
    exact (resultant_eq_zero_iff.mp hr).2 hf
  rw [galois_iff hm]
  apply not_congr
  constructor
  · rintro ⟨x,hx⟩
    have hx0 : x ≠ 0 := by
      intro he
      apply h0
      simpa [he] using hx
    exact ⟨Units.mk0 x hx0, by change _ = x^2; rw [pow_two x]; exact hx⟩
  · rintro ⟨u,hu⟩
    exact ⟨u, by rw [hu, pow_two]⟩
/-- The only premise needed for the full unit-square and Galois statements. -/
theorem both_of_residual
    (h : ∀ m : ℕ, Residual m → ¬ IsSquare (truncatedLog (m^2)).discr)
    (m : ℕ) (hm : 3 ≤ m) (ho : m % 2 = 1) :
    (¬ ∃ u : ℚˣ, (truncatedLog (m^2)).discr = (u : ℚ)^2) ∧
      Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  have hg := symmetric_iff_residual.mpr h m hm ho
  exact ⟨(galois_iff_units hm).mp hg, hg⟩

end Yamamura.Research.OddSquare

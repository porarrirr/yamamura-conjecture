module

public import Yamamura.Research.OddSquareReduction
import all Yamamura.Research.OddSquareReduction
import Yamamura.Research.OddSquareConsecutive38
import Yamamura.Research.OddSquareConsecutive58
import Yamamura.Research.OddSquareConsecutive70
import Yamamura.Research.OddSquareConsecutive81
import Yamamura.Research.OddSquareConsecutive97
import Yamamura.Research.OddSquareConsecutive111

/-! # The odd square prefix through every unsigned 64-bit root -/

public section
namespace Yamamura.Research.OddSquare.Consecutive

private theorem windows {k : ℕ} (hl : 38 ≤ k) (hu : k ≤ 125) :
    ∀ m : ℕ, m % 2 = 1 → 6 * 2^k ≤ m^2 → m^2 < 7 * 2^k → ∃ p, Detects m p := by
  by_cases h : k ≤ 57
  · exact windows38 hl h
  by_cases h : k ≤ 69
  · exact windows58 (by omega) h
  by_cases h : k ≤ 80
  · exact windows70 (by omega) h
  by_cases h : k ≤ 96
  · exact windows81 (by omega) h
  by_cases h : k ≤ 110
  · exact windows97 (by omega) h
  exact windows111 (by omega) hu

/-- The endpoints are the least roots reaching 6·2^38 and 6·2^126. -/
theorem detects {m : ℕ} (hl : 1284239 ≤ m) (hu : m < 22592555198148962257)
    (ho : m % 2 = 1) (hq : ThirdQuarter m) : ∃ p, Detects m p := by
  let k := Nat.log 2 (m^2) - 2
  change m^2 / 2^k = 6 at hq
  have hp : 0 < 2^k := by positivity
  have ha : 6 * 2^k ≤ m^2 := (Nat.le_div_iff_mul_le hp).mp hq.ge
  have hb : m^2 < 7 * 2^k := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hk : 38 ≤ k := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 37 by omega)
    have := Nat.pow_le_pow_left hl 2
    omega
  have hk' : k ≤ 125 := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 126 ≤ k by omega)
    have := Nat.pow_le_pow_left (show m ≤ 22592555198148962256 by omega) 2
    omega
  exact windows hk hk' m ho ha hb

theorem residual_lower_bound {m : ℕ} (hr : Residual m) :
    22592555198148962257 ≤ m := by
  by_contra! hu
  obtain ⟨hl, ho, hq, hno⟩ := hr
  obtain ⟨p, hp⟩ := detects hl hu ho hq
  exact hno p hp

theorem certified_prefix {m : ℕ} (hl : 3 ≤ m) (hu : m < 22592555198148962257) (ho : m % 2 = 1) :
    ¬ IsSquare (truncatedLog (m^2)).discr ∧
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  by_cases hs : m < 1284239
  · exact ⟨nonsquare_prefix hl hs ho, symmetric_prefix hl hs ho⟩
  suffices hd : ¬ IsSquare (truncatedLog (m^2)).discr from ⟨hd, (galois_iff hl).mpr hd⟩
  by_cases hq : ThirdQuarter m
  · obtain ⟨p, hp⟩ := detects (by omega) hu ho hq
    exact hp.nonsquare ho
  exact outside hl ho hq

theorem symmetric_iff_tail :
    (∀ m : ℕ, 3 ≤ m → m % 2 = 1 →
      Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2)))) ↔
    (∀ m : ℕ, 22592555198148962257 ≤ m → Residual m →
      ¬ IsSquare (truncatedLog (m^2)).discr) := by
  rw [symmetric_iff_residual]
  exact ⟨fun h m _ hr => h m hr, fun h m hr => h m (residual_lower_bound hr) hr⟩

end Yamamura.Research.OddSquare.Consecutive

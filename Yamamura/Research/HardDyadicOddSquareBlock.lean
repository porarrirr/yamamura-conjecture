module
public import Yamamura.Research.HardDyadicOddSquareBlock7
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

theorem nonsquare_in_window {q : ℕ} (hq : Odd q) (hl : 7095≤q) (hh : q≤7662) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  by_cases h0 : q<7167
  · exact shard0 q hq (by omega) h0
  by_cases h1 : q<7239
  · exact shard1 q hq (by omega) h1
  by_cases h2 : q<7311
  · exact shard2 q hq (by omega) h2
  by_cases h3 : q<7383
  · exact shard3 q hq (by omega) h3
  by_cases h4 : q<7455
  · exact shard4 q hq (by omega) h4
  by_cases h5 : q<7527
  · exact shard5 q hq (by omega) h5
  by_cases h6 : q<7599
  · exact shard6 q hq (by omega) h6
  exact shard7 q hq (by omega) (by omega)

/-- Complete hard odd-square coverage between the old cutoff and
root 10,000. The dyadic hypotheses force k=25; witness primality and the
exhaustive witness table are checked in the kernel. -/
theorem nonsquare_of_hard_odd_6002_10000 {q k : ℕ}
    (hq : Odd q) (hl : 6002≤q) (hh : q≤10000)
    (h1 : 6*2^k≤4*q^2) (h2 : 4*q^2<7*2^k) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hlo : 6002^2≤q^2 := Nat.pow_le_pow_left hl 2
  have hhi : q^2≤10000^2 := Nat.pow_le_pow_left hh 2
  have hk25 : 25≤k := by
    by_contra! he
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show k≤24 by omega)
    norm_num at hlo h
    omega
  have hk26 : k<26 := by
    by_contra! he
    have h := Nat.pow_le_pow_right (by decide : 0<2) he
    norm_num at hhi h
    omega
  have hk : k=25 := by omega
  subst k
  apply nonsquare_in_window hq
  · by_contra! h
    have hh := Nat.pow_le_pow_left (show q≤7094 by omega) 2
    norm_num at hh h1
    omega
  · by_contra! h
    have hh := Nat.pow_le_pow_left (show 7663≤q by omega) 2
    norm_num at hh h2
    omega

end Yamamura.Research.HardDyadicOddSquareBlock

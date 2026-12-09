module

public import Yamamura.Research.OddSquareBandTwoData0
public import Yamamura.Research.OddSquareBandTwoData1
public import Yamamura.Research.OddSquareBandTwoData2
public import Yamamura.Research.OddSquareBandTwoData3
public import Yamamura.Research.OddSquareBandTwoData4
public import Yamamura.Research.OddSquareBandTwoData5

@[expose] public section

namespace Yamamura.Research.OddSquareBandTwoPrefix

theorem certifiedPrefix : SquareBandWitnesses 0 2998 :=
  combine shard0 (combine shard1 (combine shard2 (combine shard3 (combine shard4 (shard5)))))

theorem exists_band_two (s : ℕ) (hs : Odd s) (hlo : 7 ≤ s) (hhi : s ≤ 6001) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ 2*p < s^2 ∧ s^2 < 3*p ∧ s^2 < p^2 ∧
      ¬ IsSquare ((3*s^2*(2^(s^2)+1) : ℕ) : ZMod p) := by
  obtain ⟨t,ht⟩ := hs
  let i := (s-7)/2
  have hi : s = 2*i+7 := by dsimp [i]; omega
  have hr : i < 2998 := by omega
  have h := certifiedPrefix i (by omega) hr
  rw [← hi] at h
  exact h

end Yamamura.Research.OddSquareBandTwoPrefix

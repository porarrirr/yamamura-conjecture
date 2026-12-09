module

public import Yamamura.Research.FiniteFirstBandData0
public import Yamamura.Research.FiniteFirstBandData1
public import Yamamura.Research.FiniteFirstBandData2
public import Yamamura.Research.FiniteFirstBandData3
public import Yamamura.Research.FiniteFirstBandData4
public import Yamamura.Research.FiniteFirstBandData5
public import Yamamura.Research.FiniteFirstBandData6
public import Yamamura.Research.FiniteFirstBandData7

@[expose] public section

namespace Yamamura.Research.FiniteFirstBandWitness

theorem allFinite : WitnessBound 0 32768 :=
  combine shard0 (combine shard1 (combine shard2 (combine shard3 (combine shard4 (combine shard5 (combine shard6 (shard7)))))))

theorem exists_below_cutoff {n : ℕ} (h : n < 131072) (h4 : n % 4 = 1)
    (hnp : ¬ n.Prime) (hns : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p < n ∧ ¬ IsSquare (n : ZMod p) := by
  have he : n = 4*(n/4)+1 := by omega
  have hBound : n/4 < 32768 := by omega
  have hh := allFinite (n/4) (by omega) hBound
  rw [← he] at hh
  exact hh hnp hns

end Yamamura.Research.FiniteFirstBandWitness

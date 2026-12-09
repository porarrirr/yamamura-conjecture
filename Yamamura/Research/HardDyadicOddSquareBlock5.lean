module
public import Yamamura.Research.HardDyadicOddSquareBlock4

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

open BandExecutableExamples

private local instance witnessPrime7455 : Fact (Nat.Prime 13894303) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7455 :
    ¬ IsSquare ((Yamamura.truncatedLog (7455^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13894303) (e := 1) <;> decide +kernel

private local instance witnessPrime7457 : Fact (Nat.Prime 13901737) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7457 :
    ¬ IsSquare ((Yamamura.truncatedLog (7457^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13901737) (e := 1) <;> decide +kernel

private local instance witnessPrime7459 : Fact (Nat.Prime 13909177) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7459 :
    ¬ IsSquare ((Yamamura.truncatedLog (7459^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13909177) (e := 1) <;> decide +kernel

private local instance witnessPrime7461 : Fact (Nat.Prime 13916641) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7461 :
    ¬ IsSquare ((Yamamura.truncatedLog (7461^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13916641) (e := 1) <;> decide +kernel

private local instance witnessPrime7463 : Fact (Nat.Prime 13924111) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7463 :
    ¬ IsSquare ((Yamamura.truncatedLog (7463^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13924111) (e := 1) <;> decide +kernel

private local instance witnessPrime7465 : Fact (Nat.Prime 13931639) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7465 :
    ¬ IsSquare ((Yamamura.truncatedLog (7465^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13931639) (e := 1) <;> decide +kernel

private local instance witnessPrime7467 : Fact (Nat.Prime 13939069) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7467 :
    ¬ IsSquare ((Yamamura.truncatedLog (7467^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13939069) (e := 1) <;> decide +kernel

private local instance witnessPrime7469 : Fact (Nat.Prime 13946501) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7469 :
    ¬ IsSquare ((Yamamura.truncatedLog (7469^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13946501) (e := 1) <;> decide +kernel

private local instance witnessPrime7471 : Fact (Nat.Prime 13953997) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7471 :
    ¬ IsSquare ((Yamamura.truncatedLog (7471^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13953997) (e := 1) <;> decide +kernel

private local instance witnessPrime7473 : Fact (Nat.Prime 13961537) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7473 :
    ¬ IsSquare ((Yamamura.truncatedLog (7473^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13961537) (e := 1) <;> decide +kernel

private local instance witnessPrime7475 : Fact (Nat.Prime 13968919) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7475 :
    ¬ IsSquare ((Yamamura.truncatedLog (7475^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13968919) (e := 1) <;> decide +kernel

private local instance witnessPrime7477 : Fact (Nat.Prime 13976399) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7477 :
    ¬ IsSquare ((Yamamura.truncatedLog (7477^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13976399) (e := 1) <;> decide +kernel

private local instance witnessPrime7479 : Fact (Nat.Prime 13983899) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7479 :
    ¬ IsSquare ((Yamamura.truncatedLog (7479^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13983899) (e := 1) <;> decide +kernel

private local instance witnessPrime7481 : Fact (Nat.Prime 13991363) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7481 :
    ¬ IsSquare ((Yamamura.truncatedLog (7481^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13991363) (e := 1) <;> decide +kernel

private local instance witnessPrime7483 : Fact (Nat.Prime 13998827) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7483 :
    ¬ IsSquare ((Yamamura.truncatedLog (7483^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13998827) (e := 1) <;> decide +kernel

private local instance witnessPrime7485 : Fact (Nat.Prime 14006309) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7485 :
    ¬ IsSquare ((Yamamura.truncatedLog (7485^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14006309) (e := 1) <;> decide +kernel

private local instance witnessPrime7487 : Fact (Nat.Prime 14013799) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7487 :
    ¬ IsSquare ((Yamamura.truncatedLog (7487^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14013799) (e := 1) <;> decide +kernel

private local instance witnessPrime7489 : Fact (Nat.Prime 14021299) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7489 :
    ¬ IsSquare ((Yamamura.truncatedLog (7489^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14021299) (e := 1) <;> decide +kernel

private local instance witnessPrime7491 : Fact (Nat.Prime 14028823) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7491 :
    ¬ IsSquare ((Yamamura.truncatedLog (7491^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14028823) (e := 1) <;> decide +kernel

private local instance witnessPrime7493 : Fact (Nat.Prime 14036263) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7493 :
    ¬ IsSquare ((Yamamura.truncatedLog (7493^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14036263) (e := 1) <;> decide +kernel

private local instance witnessPrime7495 : Fact (Nat.Prime 14043761) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7495 :
    ¬ IsSquare ((Yamamura.truncatedLog (7495^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14043761) (e := 1) <;> decide +kernel

private local instance witnessPrime7497 : Fact (Nat.Prime 14051293) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7497 :
    ¬ IsSquare ((Yamamura.truncatedLog (7497^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14051293) (e := 1) <;> decide +kernel

private local instance witnessPrime7499 : Fact (Nat.Prime 14058787) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7499 :
    ¬ IsSquare ((Yamamura.truncatedLog (7499^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14058787) (e := 1) <;> decide +kernel

private local instance witnessPrime7501 : Fact (Nat.Prime 14066309) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7501 :
    ¬ IsSquare ((Yamamura.truncatedLog (7501^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14066309) (e := 1) <;> decide +kernel

private local instance witnessPrime7503 : Fact (Nat.Prime 14073767) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7503 :
    ¬ IsSquare ((Yamamura.truncatedLog (7503^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14073767) (e := 1) <;> decide +kernel

private local instance witnessPrime7505 : Fact (Nat.Prime 14081279) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7505 :
    ¬ IsSquare ((Yamamura.truncatedLog (7505^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14081279) (e := 1) <;> decide +kernel

private local instance witnessPrime7507 : Fact (Nat.Prime 14088769) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7507 :
    ¬ IsSquare ((Yamamura.truncatedLog (7507^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14088769) (e := 1) <;> decide +kernel

private local instance witnessPrime7509 : Fact (Nat.Prime 14096393) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7509 :
    ¬ IsSquare ((Yamamura.truncatedLog (7509^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14096393) (e := 1) <;> decide +kernel

private local instance witnessPrime7511 : Fact (Nat.Prime 14103823) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7511 :
    ¬ IsSquare ((Yamamura.truncatedLog (7511^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14103823) (e := 1) <;> decide +kernel

private local instance witnessPrime7513 : Fact (Nat.Prime 14111299) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7513 :
    ¬ IsSquare ((Yamamura.truncatedLog (7513^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14111299) (e := 1) <;> decide +kernel

private local instance witnessPrime7515 : Fact (Nat.Prime 14118889) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7515 :
    ¬ IsSquare ((Yamamura.truncatedLog (7515^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14118889) (e := 1) <;> decide +kernel

private local instance witnessPrime7517 : Fact (Nat.Prime 14126353) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7517 :
    ¬ IsSquare ((Yamamura.truncatedLog (7517^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14126353) (e := 1) <;> decide +kernel

private local instance witnessPrime7519 : Fact (Nat.Prime 14133913) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7519 :
    ¬ IsSquare ((Yamamura.truncatedLog (7519^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14133913) (e := 1) <;> decide +kernel

private local instance witnessPrime7521 : Fact (Nat.Prime 14141371) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7521 :
    ¬ IsSquare ((Yamamura.truncatedLog (7521^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14141371) (e := 1) <;> decide +kernel

private local instance witnessPrime7523 : Fact (Nat.Prime 14148899) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7523 :
    ¬ IsSquare ((Yamamura.truncatedLog (7523^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14148899) (e := 1) <;> decide +kernel

private local instance witnessPrime7525 : Fact (Nat.Prime 14156407) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7525 :
    ¬ IsSquare ((Yamamura.truncatedLog (7525^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14156407) (e := 1) <;> decide +kernel

private theorem roots5 : List.range' 7455 36 2 = [7455, 7457, 7459, 7461, 7463, 7465, 7467, 7469, 7471, 7473, 7475, 7477, 7479, 7481, 7483, 7485, 7487, 7489, 7491, 7493, 7495, 7497, 7499, 7501, 7503, 7505, 7507, 7509, 7511, 7513, 7515, 7517, 7519, 7521, 7523, 7525] := by decide +kernel

theorem shard5 (q : ℕ) (hq : Odd q) (hl : 7455≤q) (hh : q<7527) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' 7455 36 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-7455)/2,by omega,by omega⟩
  rw [roots5] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree7455
  · exact degree7457
  · exact degree7459
  · exact degree7461
  · exact degree7463
  · exact degree7465
  · exact degree7467
  · exact degree7469
  · exact degree7471
  · exact degree7473
  · exact degree7475
  · exact degree7477
  · exact degree7479
  · exact degree7481
  · exact degree7483
  · exact degree7485
  · exact degree7487
  · exact degree7489
  · exact degree7491
  · exact degree7493
  · exact degree7495
  · exact degree7497
  · exact degree7499
  · exact degree7501
  · exact degree7503
  · exact degree7505
  · exact degree7507
  · exact degree7509
  · exact degree7511
  · exact degree7513
  · exact degree7515
  · exact degree7517
  · exact degree7519
  · exact degree7521
  · exact degree7523
  · exact degree7525

end Yamamura.Research.HardDyadicOddSquareBlock

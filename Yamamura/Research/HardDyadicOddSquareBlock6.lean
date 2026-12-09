module
public import Yamamura.Research.HardDyadicOddSquareBlock5

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

open BandExecutableExamples

private local instance witnessPrime7527 : Fact (Nat.Prime 14163973) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7527 :
    ¬ IsSquare ((Yamamura.truncatedLog (7527^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14163973) (e := 1) <;> decide +kernel

private local instance witnessPrime7529 : Fact (Nat.Prime 14171471) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7529 :
    ¬ IsSquare ((Yamamura.truncatedLog (7529^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14171471) (e := 1) <;> decide +kernel

private local instance witnessPrime7531 : Fact (Nat.Prime 14179019) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7531 :
    ¬ IsSquare ((Yamamura.truncatedLog (7531^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14179019) (e := 1) <;> decide +kernel

private local instance witnessPrime7533 : Fact (Nat.Prime 14186537) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7533 :
    ¬ IsSquare ((Yamamura.truncatedLog (7533^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14186537) (e := 1) <;> decide +kernel

private local instance witnessPrime7535 : Fact (Nat.Prime 14194067) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7535 :
    ¬ IsSquare ((Yamamura.truncatedLog (7535^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14194067) (e := 1) <;> decide +kernel

private local instance witnessPrime7537 : Fact (Nat.Prime 14201611) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7537 :
    ¬ IsSquare ((Yamamura.truncatedLog (7537^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14201611) (e := 1) <;> decide +kernel

private local instance witnessPrime7539 : Fact (Nat.Prime 14209183) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7539 :
    ¬ IsSquare ((Yamamura.truncatedLog (7539^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14209183) (e := 1) <;> decide +kernel

private local instance witnessPrime7541 : Fact (Nat.Prime 14216681) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7541 :
    ¬ IsSquare ((Yamamura.truncatedLog (7541^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14216681) (e := 1) <;> decide +kernel

private local instance witnessPrime7543 : Fact (Nat.Prime 14224219) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7543 :
    ¬ IsSquare ((Yamamura.truncatedLog (7543^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14224219) (e := 1) <;> decide +kernel

private local instance witnessPrime7545 : Fact (Nat.Prime 14231801) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7545 :
    ¬ IsSquare ((Yamamura.truncatedLog (7545^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14231801) (e := 1) <;> decide +kernel

private local instance witnessPrime7547 : Fact (Nat.Prime 14239331) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7547 :
    ¬ IsSquare ((Yamamura.truncatedLog (7547^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14239331) (e := 1) <;> decide +kernel

private local instance witnessPrime7549 : Fact (Nat.Prime 14246861) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7549 :
    ¬ IsSquare ((Yamamura.truncatedLog (7549^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14246861) (e := 1) <;> decide +kernel

private local instance witnessPrime7551 : Fact (Nat.Prime 14254469) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7551 :
    ¬ IsSquare ((Yamamura.truncatedLog (7551^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14254469) (e := 1) <;> decide +kernel

private local instance witnessPrime7553 : Fact (Nat.Prime 14261959) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7553 :
    ¬ IsSquare ((Yamamura.truncatedLog (7553^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14261959) (e := 1) <;> decide +kernel

private local instance witnessPrime7555 : Fact (Nat.Prime 14269553) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7555 :
    ¬ IsSquare ((Yamamura.truncatedLog (7555^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14269553) (e := 1) <;> decide +kernel

private local instance witnessPrime7557 : Fact (Nat.Prime 14277073) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7557 :
    ¬ IsSquare ((Yamamura.truncatedLog (7557^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14277073) (e := 1) <;> decide +kernel

private local instance witnessPrime7559 : Fact (Nat.Prime 14284649) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7559 :
    ¬ IsSquare ((Yamamura.truncatedLog (7559^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14284649) (e := 1) <;> decide +kernel

private local instance witnessPrime7561 : Fact (Nat.Prime 14292197) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7561 :
    ¬ IsSquare ((Yamamura.truncatedLog (7561^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14292197) (e := 1) <;> decide +kernel

private local instance witnessPrime7563 : Fact (Nat.Prime 14299763) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7563 :
    ¬ IsSquare ((Yamamura.truncatedLog (7563^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14299763) (e := 1) <;> decide +kernel

private local instance witnessPrime7565 : Fact (Nat.Prime 14307313) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7565 :
    ¬ IsSquare ((Yamamura.truncatedLog (7565^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14307313) (e := 1) <;> decide +kernel

private local instance witnessPrime7567 : Fact (Nat.Prime 14314889) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7567 :
    ¬ IsSquare ((Yamamura.truncatedLog (7567^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14314889) (e := 1) <;> decide +kernel

private local instance witnessPrime7569 : Fact (Nat.Prime 14322443) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7569 :
    ¬ IsSquare ((Yamamura.truncatedLog (7569^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14322443) (e := 1) <;> decide +kernel

private local instance witnessPrime7571 : Fact (Nat.Prime 14330077) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7571 :
    ¬ IsSquare ((Yamamura.truncatedLog (7571^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14330077) (e := 1) <;> decide +kernel

private local instance witnessPrime7573 : Fact (Nat.Prime 14337707) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7573 :
    ¬ IsSquare ((Yamamura.truncatedLog (7573^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14337707) (e := 1) <;> decide +kernel

private local instance witnessPrime7575 : Fact (Nat.Prime 14345249) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7575 :
    ¬ IsSquare ((Yamamura.truncatedLog (7575^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14345249) (e := 1) <;> decide +kernel

private local instance witnessPrime7577 : Fact (Nat.Prime 14352791) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7577 :
    ¬ IsSquare ((Yamamura.truncatedLog (7577^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14352791) (e := 1) <;> decide +kernel

private local instance witnessPrime7579 : Fact (Nat.Prime 14360369) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7579 :
    ¬ IsSquare ((Yamamura.truncatedLog (7579^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14360369) (e := 1) <;> decide +kernel

private local instance witnessPrime7581 : Fact (Nat.Prime 14367919) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7581 :
    ¬ IsSquare ((Yamamura.truncatedLog (7581^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14367919) (e := 1) <;> decide +kernel

private local instance witnessPrime7583 : Fact (Nat.Prime 14375479) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7583 :
    ¬ IsSquare ((Yamamura.truncatedLog (7583^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14375479) (e := 1) <;> decide +kernel

private local instance witnessPrime7585 : Fact (Nat.Prime 14383183) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7585 :
    ¬ IsSquare ((Yamamura.truncatedLog (7585^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14383183) (e := 1) <;> decide +kernel

private local instance witnessPrime7587 : Fact (Nat.Prime 14390671) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7587 :
    ¬ IsSquare ((Yamamura.truncatedLog (7587^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14390671) (e := 1) <;> decide +kernel

private local instance witnessPrime7589 : Fact (Nat.Prime 14398243) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7589 :
    ¬ IsSquare ((Yamamura.truncatedLog (7589^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14398243) (e := 1) <;> decide +kernel

private local instance witnessPrime7591 : Fact (Nat.Prime 14405869) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7591 :
    ¬ IsSquare ((Yamamura.truncatedLog (7591^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14405869) (e := 1) <;> decide +kernel

private local instance witnessPrime7593 : Fact (Nat.Prime 14413423) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7593 :
    ¬ IsSquare ((Yamamura.truncatedLog (7593^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14413423) (e := 1) <;> decide +kernel

private local instance witnessPrime7595 : Fact (Nat.Prime 14421047) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7595 :
    ¬ IsSquare ((Yamamura.truncatedLog (7595^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14421047) (e := 1) <;> decide +kernel

private local instance witnessPrime7597 : Fact (Nat.Prime 14428643) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7597 :
    ¬ IsSquare ((Yamamura.truncatedLog (7597^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14428643) (e := 1) <;> decide +kernel

private theorem roots6 : List.range' 7527 36 2 = [7527, 7529, 7531, 7533, 7535, 7537, 7539, 7541, 7543, 7545, 7547, 7549, 7551, 7553, 7555, 7557, 7559, 7561, 7563, 7565, 7567, 7569, 7571, 7573, 7575, 7577, 7579, 7581, 7583, 7585, 7587, 7589, 7591, 7593, 7595, 7597] := by decide +kernel

theorem shard6 (q : ℕ) (hq : Odd q) (hl : 7527≤q) (hh : q<7599) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' 7527 36 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-7527)/2,by omega,by omega⟩
  rw [roots6] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree7527
  · exact degree7529
  · exact degree7531
  · exact degree7533
  · exact degree7535
  · exact degree7537
  · exact degree7539
  · exact degree7541
  · exact degree7543
  · exact degree7545
  · exact degree7547
  · exact degree7549
  · exact degree7551
  · exact degree7553
  · exact degree7555
  · exact degree7557
  · exact degree7559
  · exact degree7561
  · exact degree7563
  · exact degree7565
  · exact degree7567
  · exact degree7569
  · exact degree7571
  · exact degree7573
  · exact degree7575
  · exact degree7577
  · exact degree7579
  · exact degree7581
  · exact degree7583
  · exact degree7585
  · exact degree7587
  · exact degree7589
  · exact degree7591
  · exact degree7593
  · exact degree7595
  · exact degree7597

end Yamamura.Research.HardDyadicOddSquareBlock

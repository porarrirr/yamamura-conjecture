module
public import Yamamura.Research.HardDyadicOddSquareBlock3

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

open BandExecutableExamples

private local instance witnessPrime7383 : Fact (Nat.Prime 13627193) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7383 :
    ¬ IsSquare ((Yamamura.truncatedLog (7383^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13627193) (e := 1) <;> decide +kernel

private local instance witnessPrime7385 : Fact (Nat.Prime 13634587) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7385 :
    ¬ IsSquare ((Yamamura.truncatedLog (7385^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13634587) (e := 1) <;> decide +kernel

private local instance witnessPrime7387 : Fact (Nat.Prime 13641961) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7387 :
    ¬ IsSquare ((Yamamura.truncatedLog (7387^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13641961) (e := 1) <;> decide +kernel

private local instance witnessPrime7389 : Fact (Nat.Prime 13649357) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7389 :
    ¬ IsSquare ((Yamamura.truncatedLog (7389^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13649357) (e := 1) <;> decide +kernel

private local instance witnessPrime7391 : Fact (Nat.Prime 13656749) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7391 :
    ¬ IsSquare ((Yamamura.truncatedLog (7391^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13656749) (e := 1) <;> decide +kernel

private local instance witnessPrime7393 : Fact (Nat.Prime 13664129) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7393 :
    ¬ IsSquare ((Yamamura.truncatedLog (7393^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13664129) (e := 1) <;> decide +kernel

private local instance witnessPrime7395 : Fact (Nat.Prime 13671521) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7395 :
    ¬ IsSquare ((Yamamura.truncatedLog (7395^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13671521) (e := 1) <;> decide +kernel

private local instance witnessPrime7397 : Fact (Nat.Prime 13678957) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7397 :
    ¬ IsSquare ((Yamamura.truncatedLog (7397^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13678957) (e := 1) <;> decide +kernel

private local instance witnessPrime7399 : Fact (Nat.Prime 13686359) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7399 :
    ¬ IsSquare ((Yamamura.truncatedLog (7399^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13686359) (e := 1) <;> decide +kernel

private local instance witnessPrime7401 : Fact (Nat.Prime 13693703) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7401 :
    ¬ IsSquare ((Yamamura.truncatedLog (7401^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13693703) (e := 1) <;> decide +kernel

private local instance witnessPrime7403 : Fact (Nat.Prime 13701139) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7403 :
    ¬ IsSquare ((Yamamura.truncatedLog (7403^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13701139) (e := 1) <;> decide +kernel

private local instance witnessPrime7405 : Fact (Nat.Prime 13708517) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7405 :
    ¬ IsSquare ((Yamamura.truncatedLog (7405^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13708517) (e := 1) <;> decide +kernel

private local instance witnessPrime7407 : Fact (Nat.Prime 13715939) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7407 :
    ¬ IsSquare ((Yamamura.truncatedLog (7407^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13715939) (e := 1) <;> decide +kernel

private local instance witnessPrime7409 : Fact (Nat.Prime 13723357) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7409 :
    ¬ IsSquare ((Yamamura.truncatedLog (7409^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13723357) (e := 1) <;> decide +kernel

private local instance witnessPrime7411 : Fact (Nat.Prime 13730807) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7411 :
    ¬ IsSquare ((Yamamura.truncatedLog (7411^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13730807) (e := 1) <;> decide +kernel

private local instance witnessPrime7413 : Fact (Nat.Prime 13738163) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7413 :
    ¬ IsSquare ((Yamamura.truncatedLog (7413^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13738163) (e := 1) <;> decide +kernel

private local instance witnessPrime7415 : Fact (Nat.Prime 13745597) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7415 :
    ¬ IsSquare ((Yamamura.truncatedLog (7415^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13745597) (e := 1) <;> decide +kernel

private local instance witnessPrime7417 : Fact (Nat.Prime 13752997) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7417 :
    ¬ IsSquare ((Yamamura.truncatedLog (7417^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13752997) (e := 1) <;> decide +kernel

private local instance witnessPrime7419 : Fact (Nat.Prime 13760407) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7419 :
    ¬ IsSquare ((Yamamura.truncatedLog (7419^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13760407) (e := 1) <;> decide +kernel

private local instance witnessPrime7421 : Fact (Nat.Prime 13767821) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7421 :
    ¬ IsSquare ((Yamamura.truncatedLog (7421^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13767821) (e := 1) <;> decide +kernel

private local instance witnessPrime7423 : Fact (Nat.Prime 13775249) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7423 :
    ¬ IsSquare ((Yamamura.truncatedLog (7423^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13775249) (e := 1) <;> decide +kernel

private local instance witnessPrime7425 : Fact (Nat.Prime 13782679) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7425 :
    ¬ IsSquare ((Yamamura.truncatedLog (7425^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13782679) (e := 1) <;> decide +kernel

private local instance witnessPrime7427 : Fact (Nat.Prime 13790083) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7427 :
    ¬ IsSquare ((Yamamura.truncatedLog (7427^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13790083) (e := 1) <;> decide +kernel

private local instance witnessPrime7429 : Fact (Nat.Prime 13797521) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7429 :
    ¬ IsSquare ((Yamamura.truncatedLog (7429^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13797521) (e := 1) <;> decide +kernel

private local instance witnessPrime7431 : Fact (Nat.Prime 13805047) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7431 :
    ¬ IsSquare ((Yamamura.truncatedLog (7431^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13805047) (e := 1) <;> decide +kernel

private local instance witnessPrime7433 : Fact (Nat.Prime 13812419) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7433 :
    ¬ IsSquare ((Yamamura.truncatedLog (7433^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13812419) (e := 1) <;> decide +kernel

private local instance witnessPrime7435 : Fact (Nat.Prime 13819811) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7435 :
    ¬ IsSquare ((Yamamura.truncatedLog (7435^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13819811) (e := 1) <;> decide +kernel

private local instance witnessPrime7437 : Fact (Nat.Prime 13827263) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7437 :
    ¬ IsSquare ((Yamamura.truncatedLog (7437^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13827263) (e := 1) <;> decide +kernel

private local instance witnessPrime7439 : Fact (Nat.Prime 13834693) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7439 :
    ¬ IsSquare ((Yamamura.truncatedLog (7439^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13834693) (e := 1) <;> decide +kernel

private local instance witnessPrime7441 : Fact (Nat.Prime 13842197) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7441 :
    ¬ IsSquare ((Yamamura.truncatedLog (7441^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13842197) (e := 1) <;> decide +kernel

private local instance witnessPrime7443 : Fact (Nat.Prime 13849571) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7443 :
    ¬ IsSquare ((Yamamura.truncatedLog (7443^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13849571) (e := 1) <;> decide +kernel

private local instance witnessPrime7445 : Fact (Nat.Prime 13857071) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7445 :
    ¬ IsSquare ((Yamamura.truncatedLog (7445^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13857071) (e := 1) <;> decide +kernel

private local instance witnessPrime7447 : Fact (Nat.Prime 13864553) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7447 :
    ¬ IsSquare ((Yamamura.truncatedLog (7447^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13864553) (e := 1) <;> decide +kernel

private local instance witnessPrime7449 : Fact (Nat.Prime 13871927) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7449 :
    ¬ IsSquare ((Yamamura.truncatedLog (7449^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13871927) (e := 1) <;> decide +kernel

private local instance witnessPrime7451 : Fact (Nat.Prime 13879387) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7451 :
    ¬ IsSquare ((Yamamura.truncatedLog (7451^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13879387) (e := 1) <;> decide +kernel

private local instance witnessPrime7453 : Fact (Nat.Prime 13886827) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7453 :
    ¬ IsSquare ((Yamamura.truncatedLog (7453^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13886827) (e := 1) <;> decide +kernel

private theorem roots4 : List.range' 7383 36 2 = [7383, 7385, 7387, 7389, 7391, 7393, 7395, 7397, 7399, 7401, 7403, 7405, 7407, 7409, 7411, 7413, 7415, 7417, 7419, 7421, 7423, 7425, 7427, 7429, 7431, 7433, 7435, 7437, 7439, 7441, 7443, 7445, 7447, 7449, 7451, 7453] := by decide +kernel

theorem shard4 (q : ℕ) (hq : Odd q) (hl : 7383≤q) (hh : q<7455) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' 7383 36 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-7383)/2,by omega,by omega⟩
  rw [roots4] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree7383
  · exact degree7385
  · exact degree7387
  · exact degree7389
  · exact degree7391
  · exact degree7393
  · exact degree7395
  · exact degree7397
  · exact degree7399
  · exact degree7401
  · exact degree7403
  · exact degree7405
  · exact degree7407
  · exact degree7409
  · exact degree7411
  · exact degree7413
  · exact degree7415
  · exact degree7417
  · exact degree7419
  · exact degree7421
  · exact degree7423
  · exact degree7425
  · exact degree7427
  · exact degree7429
  · exact degree7431
  · exact degree7433
  · exact degree7435
  · exact degree7437
  · exact degree7439
  · exact degree7441
  · exact degree7443
  · exact degree7445
  · exact degree7447
  · exact degree7449
  · exact degree7451
  · exact degree7453

end Yamamura.Research.HardDyadicOddSquareBlock

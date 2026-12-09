module
public import Yamamura.Research.HardDyadicOddSquareBlock6

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

open BandExecutableExamples

private local instance witnessPrime7599 : Fact (Nat.Prime 14436209) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7599 :
    ¬ IsSquare ((Yamamura.truncatedLog (7599^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14436209) (e := 1) <;> decide +kernel

private local instance witnessPrime7601 : Fact (Nat.Prime 14443817) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7601 :
    ¬ IsSquare ((Yamamura.truncatedLog (7601^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14443817) (e := 1) <;> decide +kernel

private local instance witnessPrime7603 : Fact (Nat.Prime 14451427) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7603 :
    ¬ IsSquare ((Yamamura.truncatedLog (7603^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14451427) (e := 1) <;> decide +kernel

private local instance witnessPrime7605 : Fact (Nat.Prime 14459021) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7605 :
    ¬ IsSquare ((Yamamura.truncatedLog (7605^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14459021) (e := 1) <;> decide +kernel

private local instance witnessPrime7607 : Fact (Nat.Prime 14466637) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7607 :
    ¬ IsSquare ((Yamamura.truncatedLog (7607^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14466637) (e := 1) <;> decide +kernel

private local instance witnessPrime7609 : Fact (Nat.Prime 14474231) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7609 :
    ¬ IsSquare ((Yamamura.truncatedLog (7609^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14474231) (e := 1) <;> decide +kernel

private local instance witnessPrime7611 : Fact (Nat.Prime 14481851) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7611 :
    ¬ IsSquare ((Yamamura.truncatedLog (7611^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14481851) (e := 1) <;> decide +kernel

private local instance witnessPrime7613 : Fact (Nat.Prime 14489539) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7613 :
    ¬ IsSquare ((Yamamura.truncatedLog (7613^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14489539) (e := 1) <;> decide +kernel

private local instance witnessPrime7615 : Fact (Nat.Prime 14497117) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7615 :
    ¬ IsSquare ((Yamamura.truncatedLog (7615^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14497117) (e := 1) <;> decide +kernel

private local instance witnessPrime7617 : Fact (Nat.Prime 14504741) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7617 :
    ¬ IsSquare ((Yamamura.truncatedLog (7617^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14504741) (e := 1) <;> decide +kernel

private local instance witnessPrime7619 : Fact (Nat.Prime 14512361) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7619 :
    ¬ IsSquare ((Yamamura.truncatedLog (7619^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14512361) (e := 1) <;> decide +kernel

private local instance witnessPrime7621 : Fact (Nat.Prime 14519917) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7621 :
    ¬ IsSquare ((Yamamura.truncatedLog (7621^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14519917) (e := 1) <;> decide +kernel

private local instance witnessPrime7623 : Fact (Nat.Prime 14527549) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7623 :
    ¬ IsSquare ((Yamamura.truncatedLog (7623^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14527549) (e := 1) <;> decide +kernel

private local instance witnessPrime7625 : Fact (Nat.Prime 14535167) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7625 :
    ¬ IsSquare ((Yamamura.truncatedLog (7625^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14535167) (e := 1) <;> decide +kernel

private local instance witnessPrime7627 : Fact (Nat.Prime 14542907) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7627 :
    ¬ IsSquare ((Yamamura.truncatedLog (7627^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14542907) (e := 1) <;> decide +kernel

private local instance witnessPrime7629 : Fact (Nat.Prime 14550413) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7629 :
    ¬ IsSquare ((Yamamura.truncatedLog (7629^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14550413) (e := 1) <;> decide +kernel

private local instance witnessPrime7631 : Fact (Nat.Prime 14558059) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7631 :
    ¬ IsSquare ((Yamamura.truncatedLog (7631^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14558059) (e := 1) <;> decide +kernel

private local instance witnessPrime7633 : Fact (Nat.Prime 14565709) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7633 :
    ¬ IsSquare ((Yamamura.truncatedLog (7633^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14565709) (e := 1) <;> decide +kernel

private local instance witnessPrime7635 : Fact (Nat.Prime 14573333) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7635 :
    ¬ IsSquare ((Yamamura.truncatedLog (7635^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14573333) (e := 1) <;> decide +kernel

private local instance witnessPrime7637 : Fact (Nat.Prime 14580971) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7637 :
    ¬ IsSquare ((Yamamura.truncatedLog (7637^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14580971) (e := 1) <;> decide +kernel

private local instance witnessPrime7639 : Fact (Nat.Prime 14588593) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7639 :
    ¬ IsSquare ((Yamamura.truncatedLog (7639^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14588593) (e := 1) <;> decide +kernel

private local instance witnessPrime7641 : Fact (Nat.Prime 14596223) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7641 :
    ¬ IsSquare ((Yamamura.truncatedLog (7641^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14596223) (e := 1) <;> decide +kernel

private local instance witnessPrime7643 : Fact (Nat.Prime 14603899) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7643 :
    ¬ IsSquare ((Yamamura.truncatedLog (7643^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14603899) (e := 1) <;> decide +kernel

private local instance witnessPrime7645 : Fact (Nat.Prime 14611549) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7645 :
    ¬ IsSquare ((Yamamura.truncatedLog (7645^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14611549) (e := 1) <;> decide +kernel

private local instance witnessPrime7647 : Fact (Nat.Prime 14619179) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7647 :
    ¬ IsSquare ((Yamamura.truncatedLog (7647^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14619179) (e := 1) <;> decide +kernel

private local instance witnessPrime7649 : Fact (Nat.Prime 14626849) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7649 :
    ¬ IsSquare ((Yamamura.truncatedLog (7649^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14626849) (e := 1) <;> decide +kernel

private local instance witnessPrime7651 : Fact (Nat.Prime 14634481) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7651 :
    ¬ IsSquare ((Yamamura.truncatedLog (7651^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14634481) (e := 1) <;> decide +kernel

private local instance witnessPrime7653 : Fact (Nat.Prime 14642107) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7653 :
    ¬ IsSquare ((Yamamura.truncatedLog (7653^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14642107) (e := 1) <;> decide +kernel

private local instance witnessPrime7655 : Fact (Nat.Prime 14649787) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7655 :
    ¬ IsSquare ((Yamamura.truncatedLog (7655^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14649787) (e := 1) <;> decide +kernel

private local instance witnessPrime7657 : Fact (Nat.Prime 14657473) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7657 :
    ¬ IsSquare ((Yamamura.truncatedLog (7657^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14657473) (e := 1) <;> decide +kernel

private local instance witnessPrime7659 : Fact (Nat.Prime 14665127) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7659 :
    ¬ IsSquare ((Yamamura.truncatedLog (7659^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14665127) (e := 1) <;> decide +kernel

private local instance witnessPrime7661 : Fact (Nat.Prime 14672743) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7661 :
    ¬ IsSquare ((Yamamura.truncatedLog (7661^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 14672743) (e := 1) <;> decide +kernel

private theorem roots7 : List.range' 7599 32 2 = [7599, 7601, 7603, 7605, 7607, 7609, 7611, 7613, 7615, 7617, 7619, 7621, 7623, 7625, 7627, 7629, 7631, 7633, 7635, 7637, 7639, 7641, 7643, 7645, 7647, 7649, 7651, 7653, 7655, 7657, 7659, 7661] := by decide +kernel

theorem shard7 (q : ℕ) (hq : Odd q) (hl : 7599≤q) (hh : q<7663) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' 7599 32 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-7599)/2,by omega,by omega⟩
  rw [roots7] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree7599
  · exact degree7601
  · exact degree7603
  · exact degree7605
  · exact degree7607
  · exact degree7609
  · exact degree7611
  · exact degree7613
  · exact degree7615
  · exact degree7617
  · exact degree7619
  · exact degree7621
  · exact degree7623
  · exact degree7625
  · exact degree7627
  · exact degree7629
  · exact degree7631
  · exact degree7633
  · exact degree7635
  · exact degree7637
  · exact degree7639
  · exact degree7641
  · exact degree7643
  · exact degree7645
  · exact degree7647
  · exact degree7649
  · exact degree7651
  · exact degree7653
  · exact degree7655
  · exact degree7657
  · exact degree7659
  · exact degree7661

end Yamamura.Research.HardDyadicOddSquareBlock

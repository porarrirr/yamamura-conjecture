module
public import Yamamura.Research.BandExecutableExamples
public import Yamamura.Research.OddSquareBandTwoPrefix

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

open BandExecutableExamples

private local instance witnessPrime7095 : Fact (Nat.Prime 12584771) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7095 :
    ¬ IsSquare ((Yamamura.truncatedLog (7095^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12584771) (e := 1) <;> decide +kernel

private local instance witnessPrime7097 : Fact (Nat.Prime 12591857) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7097 :
    ¬ IsSquare ((Yamamura.truncatedLog (7097^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12591857) (e := 1) <;> decide +kernel

private local instance witnessPrime7099 : Fact (Nat.Prime 12598967) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7099 :
    ¬ IsSquare ((Yamamura.truncatedLog (7099^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12598967) (e := 1) <;> decide +kernel

private local instance witnessPrime7101 : Fact (Nat.Prime 12606059) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7101 :
    ¬ IsSquare ((Yamamura.truncatedLog (7101^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12606059) (e := 1) <;> decide +kernel

private local instance witnessPrime7103 : Fact (Nat.Prime 12613171) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7103 :
    ¬ IsSquare ((Yamamura.truncatedLog (7103^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12613171) (e := 1) <;> decide +kernel

private local instance witnessPrime7105 : Fact (Nat.Prime 12620263) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7105 :
    ¬ IsSquare ((Yamamura.truncatedLog (7105^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12620263) (e := 1) <;> decide +kernel

private local instance witnessPrime7107 : Fact (Nat.Prime 12627431) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7107 :
    ¬ IsSquare ((Yamamura.truncatedLog (7107^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12627431) (e := 1) <;> decide +kernel

private local instance witnessPrime7109 : Fact (Nat.Prime 12634471) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7109 :
    ¬ IsSquare ((Yamamura.truncatedLog (7109^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12634471) (e := 1) <;> decide +kernel

private local instance witnessPrime7111 : Fact (Nat.Prime 12641609) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7111 :
    ¬ IsSquare ((Yamamura.truncatedLog (7111^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12641609) (e := 1) <;> decide +kernel

private local instance witnessPrime7113 : Fact (Nat.Prime 12648761) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7113 :
    ¬ IsSquare ((Yamamura.truncatedLog (7113^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12648761) (e := 1) <;> decide +kernel

private local instance witnessPrime7115 : Fact (Nat.Prime 12655807) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7115 :
    ¬ IsSquare ((Yamamura.truncatedLog (7115^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12655807) (e := 1) <;> decide +kernel

private local instance witnessPrime7117 : Fact (Nat.Prime 12662959) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7117 :
    ¬ IsSquare ((Yamamura.truncatedLog (7117^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12662959) (e := 1) <;> decide +kernel

private local instance witnessPrime7119 : Fact (Nat.Prime 12670069) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7119 :
    ¬ IsSquare ((Yamamura.truncatedLog (7119^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12670069) (e := 1) <;> decide +kernel

private local instance witnessPrime7121 : Fact (Nat.Prime 12677173) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7121 :
    ¬ IsSquare ((Yamamura.truncatedLog (7121^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12677173) (e := 1) <;> decide +kernel

private local instance witnessPrime7123 : Fact (Nat.Prime 12684289) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7123 :
    ¬ IsSquare ((Yamamura.truncatedLog (7123^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12684289) (e := 1) <;> decide +kernel

private local instance witnessPrime7125 : Fact (Nat.Prime 12691417) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7125 :
    ¬ IsSquare ((Yamamura.truncatedLog (7125^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12691417) (e := 1) <;> decide +kernel

private local instance witnessPrime7127 : Fact (Nat.Prime 12698551) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7127 :
    ¬ IsSquare ((Yamamura.truncatedLog (7127^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12698551) (e := 1) <;> decide +kernel

private local instance witnessPrime7129 : Fact (Nat.Prime 12705697) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7129 :
    ¬ IsSquare ((Yamamura.truncatedLog (7129^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12705697) (e := 1) <;> decide +kernel

private local instance witnessPrime7131 : Fact (Nat.Prime 12712807) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7131 :
    ¬ IsSquare ((Yamamura.truncatedLog (7131^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12712807) (e := 1) <;> decide +kernel

private local instance witnessPrime7133 : Fact (Nat.Prime 12719929) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7133 :
    ¬ IsSquare ((Yamamura.truncatedLog (7133^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12719929) (e := 1) <;> decide +kernel

private local instance witnessPrime7135 : Fact (Nat.Prime 12727069) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7135 :
    ¬ IsSquare ((Yamamura.truncatedLog (7135^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12727069) (e := 1) <;> decide +kernel

private local instance witnessPrime7137 : Fact (Nat.Prime 12734243) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7137 :
    ¬ IsSquare ((Yamamura.truncatedLog (7137^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12734243) (e := 1) <;> decide +kernel

private local instance witnessPrime7139 : Fact (Nat.Prime 12741361) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7139 :
    ¬ IsSquare ((Yamamura.truncatedLog (7139^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12741361) (e := 1) <;> decide +kernel

private local instance witnessPrime7141 : Fact (Nat.Prime 12748513) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7141 :
    ¬ IsSquare ((Yamamura.truncatedLog (7141^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12748513) (e := 1) <;> decide +kernel

private local instance witnessPrime7143 : Fact (Nat.Prime 12755657) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7143 :
    ¬ IsSquare ((Yamamura.truncatedLog (7143^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12755657) (e := 1) <;> decide +kernel

private local instance witnessPrime7145 : Fact (Nat.Prime 12762781) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7145 :
    ¬ IsSquare ((Yamamura.truncatedLog (7145^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12762781) (e := 1) <;> decide +kernel

private local instance witnessPrime7147 : Fact (Nat.Prime 12769927) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7147 :
    ¬ IsSquare ((Yamamura.truncatedLog (7147^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12769927) (e := 1) <;> decide +kernel

private local instance witnessPrime7149 : Fact (Nat.Prime 12777073) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7149 :
    ¬ IsSquare ((Yamamura.truncatedLog (7149^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12777073) (e := 1) <;> decide +kernel

private local instance witnessPrime7151 : Fact (Nat.Prime 12784217) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7151 :
    ¬ IsSquare ((Yamamura.truncatedLog (7151^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12784217) (e := 1) <;> decide +kernel

private local instance witnessPrime7153 : Fact (Nat.Prime 12791399) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7153 :
    ¬ IsSquare ((Yamamura.truncatedLog (7153^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12791399) (e := 1) <;> decide +kernel

private local instance witnessPrime7155 : Fact (Nat.Prime 12798509) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7155 :
    ¬ IsSquare ((Yamamura.truncatedLog (7155^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12798509) (e := 1) <;> decide +kernel

private local instance witnessPrime7157 : Fact (Nat.Prime 12805673) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7157 :
    ¬ IsSquare ((Yamamura.truncatedLog (7157^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12805673) (e := 1) <;> decide +kernel

private local instance witnessPrime7159 : Fact (Nat.Prime 12812851) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7159 :
    ¬ IsSquare ((Yamamura.truncatedLog (7159^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12812851) (e := 1) <;> decide +kernel

private local instance witnessPrime7161 : Fact (Nat.Prime 12820009) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7161 :
    ¬ IsSquare ((Yamamura.truncatedLog (7161^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12820009) (e := 1) <;> decide +kernel

private local instance witnessPrime7163 : Fact (Nat.Prime 12827161) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7163 :
    ¬ IsSquare ((Yamamura.truncatedLog (7163^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12827161) (e := 1) <;> decide +kernel

private local instance witnessPrime7165 : Fact (Nat.Prime 12834347) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7165 :
    ¬ IsSquare ((Yamamura.truncatedLog (7165^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12834347) (e := 1) <;> decide +kernel

private theorem roots0 : List.range' 7095 36 2 = [7095, 7097, 7099, 7101, 7103, 7105, 7107, 7109, 7111, 7113, 7115, 7117, 7119, 7121, 7123, 7125, 7127, 7129, 7131, 7133, 7135, 7137, 7139, 7141, 7143, 7145, 7147, 7149, 7151, 7153, 7155, 7157, 7159, 7161, 7163, 7165] := by decide +kernel

theorem shard0 (q : ℕ) (hq : Odd q) (hl : 7095≤q) (hh : q<7167) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' 7095 36 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-7095)/2,by omega,by omega⟩
  rw [roots0] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree7095
  · exact degree7097
  · exact degree7099
  · exact degree7101
  · exact degree7103
  · exact degree7105
  · exact degree7107
  · exact degree7109
  · exact degree7111
  · exact degree7113
  · exact degree7115
  · exact degree7117
  · exact degree7119
  · exact degree7121
  · exact degree7123
  · exact degree7125
  · exact degree7127
  · exact degree7129
  · exact degree7131
  · exact degree7133
  · exact degree7135
  · exact degree7137
  · exact degree7139
  · exact degree7141
  · exact degree7143
  · exact degree7145
  · exact degree7147
  · exact degree7149
  · exact degree7151
  · exact degree7153
  · exact degree7155
  · exact degree7157
  · exact degree7159
  · exact degree7161
  · exact degree7163
  · exact degree7165

end Yamamura.Research.HardDyadicOddSquareBlock

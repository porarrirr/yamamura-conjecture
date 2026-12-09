module
public import Yamamura.Research.HardDyadicOddSquareBlock0

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

open BandExecutableExamples

private local instance witnessPrime7167 : Fact (Nat.Prime 12841523) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7167 :
    ¬ IsSquare ((Yamamura.truncatedLog (7167^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12841523) (e := 1) <;> decide +kernel

private local instance witnessPrime7169 : Fact (Nat.Prime 12848659) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7169 :
    ¬ IsSquare ((Yamamura.truncatedLog (7169^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12848659) (e := 1) <;> decide +kernel

private local instance witnessPrime7171 : Fact (Nat.Prime 12855851) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7171 :
    ¬ IsSquare ((Yamamura.truncatedLog (7171^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12855851) (e := 1) <;> decide +kernel

private local instance witnessPrime7173 : Fact (Nat.Prime 12863027) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7173 :
    ¬ IsSquare ((Yamamura.truncatedLog (7173^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12863027) (e := 1) <;> decide +kernel

private local instance witnessPrime7175 : Fact (Nat.Prime 12870167) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7175 :
    ¬ IsSquare ((Yamamura.truncatedLog (7175^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12870167) (e := 1) <;> decide +kernel

private local instance witnessPrime7177 : Fact (Nat.Prime 12877391) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7177 :
    ¬ IsSquare ((Yamamura.truncatedLog (7177^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12877391) (e := 1) <;> decide +kernel

private local instance witnessPrime7179 : Fact (Nat.Prime 12884567) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7179 :
    ¬ IsSquare ((Yamamura.truncatedLog (7179^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12884567) (e := 1) <;> decide +kernel

private local instance witnessPrime7181 : Fact (Nat.Prime 12891713) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7181 :
    ¬ IsSquare ((Yamamura.truncatedLog (7181^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12891713) (e := 1) <;> decide +kernel

private local instance witnessPrime7183 : Fact (Nat.Prime 12898901) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7183 :
    ¬ IsSquare ((Yamamura.truncatedLog (7183^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12898901) (e := 1) <;> decide +kernel

private local instance witnessPrime7185 : Fact (Nat.Prime 12906107) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7185 :
    ¬ IsSquare ((Yamamura.truncatedLog (7185^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12906107) (e := 1) <;> decide +kernel

private local instance witnessPrime7187 : Fact (Nat.Prime 12913249) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7187 :
    ¬ IsSquare ((Yamamura.truncatedLog (7187^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12913249) (e := 1) <;> decide +kernel

private local instance witnessPrime7189 : Fact (Nat.Prime 12920461) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7189 :
    ¬ IsSquare ((Yamamura.truncatedLog (7189^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12920461) (e := 1) <;> decide +kernel

private local instance witnessPrime7191 : Fact (Nat.Prime 12927661) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7191 :
    ¬ IsSquare ((Yamamura.truncatedLog (7191^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12927661) (e := 1) <;> decide +kernel

private local instance witnessPrime7193 : Fact (Nat.Prime 12934861) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7193 :
    ¬ IsSquare ((Yamamura.truncatedLog (7193^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12934861) (e := 1) <;> decide +kernel

private local instance witnessPrime7195 : Fact (Nat.Prime 12942023) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7195 :
    ¬ IsSquare ((Yamamura.truncatedLog (7195^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12942023) (e := 1) <;> decide +kernel

private local instance witnessPrime7197 : Fact (Nat.Prime 12949243) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7197 :
    ¬ IsSquare ((Yamamura.truncatedLog (7197^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12949243) (e := 1) <;> decide +kernel

private local instance witnessPrime7199 : Fact (Nat.Prime 12956477) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7199 :
    ¬ IsSquare ((Yamamura.truncatedLog (7199^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12956477) (e := 1) <;> decide +kernel

private local instance witnessPrime7201 : Fact (Nat.Prime 12963607) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7201 :
    ¬ IsSquare ((Yamamura.truncatedLog (7201^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12963607) (e := 1) <;> decide +kernel

private local instance witnessPrime7203 : Fact (Nat.Prime 12970807) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7203 :
    ¬ IsSquare ((Yamamura.truncatedLog (7203^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12970807) (e := 1) <;> decide +kernel

private local instance witnessPrime7205 : Fact (Nat.Prime 12978047) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7205 :
    ¬ IsSquare ((Yamamura.truncatedLog (7205^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12978047) (e := 1) <;> decide +kernel

private local instance witnessPrime7207 : Fact (Nat.Prime 12985223) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7207 :
    ¬ IsSquare ((Yamamura.truncatedLog (7207^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12985223) (e := 1) <;> decide +kernel

private local instance witnessPrime7209 : Fact (Nat.Prime 12992459) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7209 :
    ¬ IsSquare ((Yamamura.truncatedLog (7209^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12992459) (e := 1) <;> decide +kernel

private local instance witnessPrime7211 : Fact (Nat.Prime 12999653) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7211 :
    ¬ IsSquare ((Yamamura.truncatedLog (7211^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12999653) (e := 1) <;> decide +kernel

private local instance witnessPrime7213 : Fact (Nat.Prime 13006867) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7213 :
    ¬ IsSquare ((Yamamura.truncatedLog (7213^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13006867) (e := 1) <;> decide +kernel

private local instance witnessPrime7215 : Fact (Nat.Prime 13014073) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7215 :
    ¬ IsSquare ((Yamamura.truncatedLog (7215^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13014073) (e := 1) <;> decide +kernel

private local instance witnessPrime7217 : Fact (Nat.Prime 13021273) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7217 :
    ¬ IsSquare ((Yamamura.truncatedLog (7217^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13021273) (e := 1) <;> decide +kernel

private local instance witnessPrime7219 : Fact (Nat.Prime 13028501) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7219 :
    ¬ IsSquare ((Yamamura.truncatedLog (7219^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13028501) (e := 1) <;> decide +kernel

private local instance witnessPrime7221 : Fact (Nat.Prime 13035769) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7221 :
    ¬ IsSquare ((Yamamura.truncatedLog (7221^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13035769) (e := 1) <;> decide +kernel

private local instance witnessPrime7223 : Fact (Nat.Prime 13043053) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7223 :
    ¬ IsSquare ((Yamamura.truncatedLog (7223^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13043053) (e := 1) <;> decide +kernel

private local instance witnessPrime7225 : Fact (Nat.Prime 13050197) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7225 :
    ¬ IsSquare ((Yamamura.truncatedLog (7225^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13050197) (e := 1) <;> decide +kernel

private local instance witnessPrime7227 : Fact (Nat.Prime 13057403) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7227 :
    ¬ IsSquare ((Yamamura.truncatedLog (7227^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13057403) (e := 1) <;> decide +kernel

private local instance witnessPrime7229 : Fact (Nat.Prime 13064657) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7229 :
    ¬ IsSquare ((Yamamura.truncatedLog (7229^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13064657) (e := 1) <;> decide +kernel

private local instance witnessPrime7231 : Fact (Nat.Prime 13071847) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7231 :
    ¬ IsSquare ((Yamamura.truncatedLog (7231^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13071847) (e := 1) <;> decide +kernel

private local instance witnessPrime7233 : Fact (Nat.Prime 13079081) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7233 :
    ¬ IsSquare ((Yamamura.truncatedLog (7233^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13079081) (e := 1) <;> decide +kernel

private local instance witnessPrime7235 : Fact (Nat.Prime 13086331) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7235 :
    ¬ IsSquare ((Yamamura.truncatedLog (7235^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13086331) (e := 1) <;> decide +kernel

private local instance witnessPrime7237 : Fact (Nat.Prime 13093571) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7237 :
    ¬ IsSquare ((Yamamura.truncatedLog (7237^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13093571) (e := 1) <;> decide +kernel

private theorem roots1 : List.range' 7167 36 2 = [7167, 7169, 7171, 7173, 7175, 7177, 7179, 7181, 7183, 7185, 7187, 7189, 7191, 7193, 7195, 7197, 7199, 7201, 7203, 7205, 7207, 7209, 7211, 7213, 7215, 7217, 7219, 7221, 7223, 7225, 7227, 7229, 7231, 7233, 7235, 7237] := by decide +kernel

theorem shard1 (q : ℕ) (hq : Odd q) (hl : 7167≤q) (hh : q<7239) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' 7167 36 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-7167)/2,by omega,by omega⟩
  rw [roots1] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree7167
  · exact degree7169
  · exact degree7171
  · exact degree7173
  · exact degree7175
  · exact degree7177
  · exact degree7179
  · exact degree7181
  · exact degree7183
  · exact degree7185
  · exact degree7187
  · exact degree7189
  · exact degree7191
  · exact degree7193
  · exact degree7195
  · exact degree7197
  · exact degree7199
  · exact degree7201
  · exact degree7203
  · exact degree7205
  · exact degree7207
  · exact degree7209
  · exact degree7211
  · exact degree7213
  · exact degree7215
  · exact degree7217
  · exact degree7219
  · exact degree7221
  · exact degree7223
  · exact degree7225
  · exact degree7227
  · exact degree7229
  · exact degree7231
  · exact degree7233
  · exact degree7235
  · exact degree7237

end Yamamura.Research.HardDyadicOddSquareBlock

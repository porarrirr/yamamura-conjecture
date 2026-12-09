module
public import Yamamura.Research.HardDyadicOddSquareBlock1

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

open BandExecutableExamples

private local instance witnessPrime7239 : Fact (Nat.Prime 13100783) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7239 :
    ¬ IsSquare ((Yamamura.truncatedLog (7239^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13100783) (e := 1) <;> decide +kernel

private local instance witnessPrime7241 : Fact (Nat.Prime 13108033) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7241 :
    ¬ IsSquare ((Yamamura.truncatedLog (7241^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13108033) (e := 1) <;> decide +kernel

private local instance witnessPrime7243 : Fact (Nat.Prime 13115281) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7243 :
    ¬ IsSquare ((Yamamura.truncatedLog (7243^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13115281) (e := 1) <;> decide +kernel

private local instance witnessPrime7245 : Fact (Nat.Prime 13122607) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7245 :
    ¬ IsSquare ((Yamamura.truncatedLog (7245^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13122607) (e := 1) <;> decide +kernel

private local instance witnessPrime7247 : Fact (Nat.Prime 13129769) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7247 :
    ¬ IsSquare ((Yamamura.truncatedLog (7247^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13129769) (e := 1) <;> decide +kernel

private local instance witnessPrime7249 : Fact (Nat.Prime 13137011) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7249 :
    ¬ IsSquare ((Yamamura.truncatedLog (7249^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13137011) (e := 1) <;> decide +kernel

private local instance witnessPrime7251 : Fact (Nat.Prime 13144259) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7251 :
    ¬ IsSquare ((Yamamura.truncatedLog (7251^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13144259) (e := 1) <;> decide +kernel

private local instance witnessPrime7253 : Fact (Nat.Prime 13151527) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7253 :
    ¬ IsSquare ((Yamamura.truncatedLog (7253^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13151527) (e := 1) <;> decide +kernel

private local instance witnessPrime7255 : Fact (Nat.Prime 13158763) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7255 :
    ¬ IsSquare ((Yamamura.truncatedLog (7255^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13158763) (e := 1) <;> decide +kernel

private local instance witnessPrime7257 : Fact (Nat.Prime 13166047) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7257 :
    ¬ IsSquare ((Yamamura.truncatedLog (7257^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13166047) (e := 1) <;> decide +kernel

private local instance witnessPrime7259 : Fact (Nat.Prime 13173271) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7259 :
    ¬ IsSquare ((Yamamura.truncatedLog (7259^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13173271) (e := 1) <;> decide +kernel

private local instance witnessPrime7261 : Fact (Nat.Prime 13180571) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7261 :
    ¬ IsSquare ((Yamamura.truncatedLog (7261^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13180571) (e := 1) <;> decide +kernel

private local instance witnessPrime7263 : Fact (Nat.Prime 13187851) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7263 :
    ¬ IsSquare ((Yamamura.truncatedLog (7263^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13187851) (e := 1) <;> decide +kernel

private local instance witnessPrime7265 : Fact (Nat.Prime 13195067) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7265 :
    ¬ IsSquare ((Yamamura.truncatedLog (7265^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13195067) (e := 1) <;> decide +kernel

private local instance witnessPrime7267 : Fact (Nat.Prime 13202341) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7267 :
    ¬ IsSquare ((Yamamura.truncatedLog (7267^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13202341) (e := 1) <;> decide +kernel

private local instance witnessPrime7269 : Fact (Nat.Prime 13209593) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7269 :
    ¬ IsSquare ((Yamamura.truncatedLog (7269^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13209593) (e := 1) <;> decide +kernel

private local instance witnessPrime7271 : Fact (Nat.Prime 13216901) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7271 :
    ¬ IsSquare ((Yamamura.truncatedLog (7271^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13216901) (e := 1) <;> decide +kernel

private local instance witnessPrime7273 : Fact (Nat.Prime 13224137) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7273 :
    ¬ IsSquare ((Yamamura.truncatedLog (7273^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13224137) (e := 1) <;> decide +kernel

private local instance witnessPrime7275 : Fact (Nat.Prime 13231411) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7275 :
    ¬ IsSquare ((Yamamura.truncatedLog (7275^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13231411) (e := 1) <;> decide +kernel

private local instance witnessPrime7277 : Fact (Nat.Prime 13238689) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7277 :
    ¬ IsSquare ((Yamamura.truncatedLog (7277^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13238689) (e := 1) <;> decide +kernel

private local instance witnessPrime7279 : Fact (Nat.Prime 13246003) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7279 :
    ¬ IsSquare ((Yamamura.truncatedLog (7279^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13246003) (e := 1) <;> decide +kernel

private local instance witnessPrime7281 : Fact (Nat.Prime 13253249) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7281 :
    ¬ IsSquare ((Yamamura.truncatedLog (7281^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13253249) (e := 1) <;> decide +kernel

private local instance witnessPrime7283 : Fact (Nat.Prime 13260551) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7283 :
    ¬ IsSquare ((Yamamura.truncatedLog (7283^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13260551) (e := 1) <;> decide +kernel

private local instance witnessPrime7285 : Fact (Nat.Prime 13267847) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7285 :
    ¬ IsSquare ((Yamamura.truncatedLog (7285^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13267847) (e := 1) <;> decide +kernel

private local instance witnessPrime7287 : Fact (Nat.Prime 13275107) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7287 :
    ¬ IsSquare ((Yamamura.truncatedLog (7287^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13275107) (e := 1) <;> decide +kernel

private local instance witnessPrime7289 : Fact (Nat.Prime 13282411) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7289 :
    ¬ IsSquare ((Yamamura.truncatedLog (7289^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13282411) (e := 1) <;> decide +kernel

private local instance witnessPrime7291 : Fact (Nat.Prime 13289677) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7291 :
    ¬ IsSquare ((Yamamura.truncatedLog (7291^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13289677) (e := 1) <;> decide +kernel

private local instance witnessPrime7293 : Fact (Nat.Prime 13297003) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7293 :
    ¬ IsSquare ((Yamamura.truncatedLog (7293^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13297003) (e := 1) <;> decide +kernel

private local instance witnessPrime7295 : Fact (Nat.Prime 13304293) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7295 :
    ¬ IsSquare ((Yamamura.truncatedLog (7295^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13304293) (e := 1) <;> decide +kernel

private local instance witnessPrime7297 : Fact (Nat.Prime 13311581) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7297 :
    ¬ IsSquare ((Yamamura.truncatedLog (7297^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13311581) (e := 1) <;> decide +kernel

private local instance witnessPrime7299 : Fact (Nat.Prime 13318897) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7299 :
    ¬ IsSquare ((Yamamura.truncatedLog (7299^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13318897) (e := 1) <;> decide +kernel

private local instance witnessPrime7301 : Fact (Nat.Prime 13326191) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7301 :
    ¬ IsSquare ((Yamamura.truncatedLog (7301^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13326191) (e := 1) <;> decide +kernel

private local instance witnessPrime7303 : Fact (Nat.Prime 13333511) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7303 :
    ¬ IsSquare ((Yamamura.truncatedLog (7303^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13333511) (e := 1) <;> decide +kernel

private local instance witnessPrime7305 : Fact (Nat.Prime 13340791) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7305 :
    ¬ IsSquare ((Yamamura.truncatedLog (7305^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13340791) (e := 1) <;> decide +kernel

private local instance witnessPrime7307 : Fact (Nat.Prime 13348099) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7307 :
    ¬ IsSquare ((Yamamura.truncatedLog (7307^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13348099) (e := 1) <;> decide +kernel

private local instance witnessPrime7309 : Fact (Nat.Prime 13355437) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7309 :
    ¬ IsSquare ((Yamamura.truncatedLog (7309^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13355437) (e := 1) <;> decide +kernel

private theorem roots2 : List.range' 7239 36 2 = [7239, 7241, 7243, 7245, 7247, 7249, 7251, 7253, 7255, 7257, 7259, 7261, 7263, 7265, 7267, 7269, 7271, 7273, 7275, 7277, 7279, 7281, 7283, 7285, 7287, 7289, 7291, 7293, 7295, 7297, 7299, 7301, 7303, 7305, 7307, 7309] := by decide +kernel

theorem shard2 (q : ℕ) (hq : Odd q) (hl : 7239≤q) (hh : q<7311) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' 7239 36 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-7239)/2,by omega,by omega⟩
  rw [roots2] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree7239
  · exact degree7241
  · exact degree7243
  · exact degree7245
  · exact degree7247
  · exact degree7249
  · exact degree7251
  · exact degree7253
  · exact degree7255
  · exact degree7257
  · exact degree7259
  · exact degree7261
  · exact degree7263
  · exact degree7265
  · exact degree7267
  · exact degree7269
  · exact degree7271
  · exact degree7273
  · exact degree7275
  · exact degree7277
  · exact degree7279
  · exact degree7281
  · exact degree7283
  · exact degree7285
  · exact degree7287
  · exact degree7289
  · exact degree7291
  · exact degree7293
  · exact degree7295
  · exact degree7297
  · exact degree7299
  · exact degree7301
  · exact degree7303
  · exact degree7305
  · exact degree7307
  · exact degree7309

end Yamamura.Research.HardDyadicOddSquareBlock

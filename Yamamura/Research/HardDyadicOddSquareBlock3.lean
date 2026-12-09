module
public import Yamamura.Research.HardDyadicOddSquareBlock2

@[expose] public section

namespace Yamamura.Research.HardDyadicOddSquareBlock

open BandExecutableExamples

private local instance witnessPrime7311 : Fact (Nat.Prime 13362709) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7311 :
    ¬ IsSquare ((Yamamura.truncatedLog (7311^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13362709) (e := 1) <;> decide +kernel

private local instance witnessPrime7313 : Fact (Nat.Prime 13370029) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7313 :
    ¬ IsSquare ((Yamamura.truncatedLog (7313^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13370029) (e := 1) <;> decide +kernel

private local instance witnessPrime7315 : Fact (Nat.Prime 13377319) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7315 :
    ¬ IsSquare ((Yamamura.truncatedLog (7315^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13377319) (e := 1) <;> decide +kernel

private local instance witnessPrime7317 : Fact (Nat.Prime 13384667) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7317 :
    ¬ IsSquare ((Yamamura.truncatedLog (7317^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13384667) (e := 1) <;> decide +kernel

private local instance witnessPrime7319 : Fact (Nat.Prime 13391977) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7319 :
    ¬ IsSquare ((Yamamura.truncatedLog (7319^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13391977) (e := 1) <;> decide +kernel

private local instance witnessPrime7321 : Fact (Nat.Prime 13399283) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7321 :
    ¬ IsSquare ((Yamamura.truncatedLog (7321^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13399283) (e := 1) <;> decide +kernel

private local instance witnessPrime7323 : Fact (Nat.Prime 13406737) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7323 :
    ¬ IsSquare ((Yamamura.truncatedLog (7323^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13406737) (e := 1) <;> decide +kernel

private local instance witnessPrime7325 : Fact (Nat.Prime 13413919) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7325 :
    ¬ IsSquare ((Yamamura.truncatedLog (7325^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13413919) (e := 1) <;> decide +kernel

private local instance witnessPrime7327 : Fact (Nat.Prime 13421251) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7327 :
    ¬ IsSquare ((Yamamura.truncatedLog (7327^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13421251) (e := 1) <;> decide +kernel

private local instance witnessPrime7329 : Fact (Nat.Prime 13428563) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7329 :
    ¬ IsSquare ((Yamamura.truncatedLog (7329^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13428563) (e := 1) <;> decide +kernel

private local instance witnessPrime7331 : Fact (Nat.Prime 13436009) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7331 :
    ¬ IsSquare ((Yamamura.truncatedLog (7331^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13436009) (e := 1) <;> decide +kernel

private local instance witnessPrime7333 : Fact (Nat.Prime 13443239) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7333 :
    ¬ IsSquare ((Yamamura.truncatedLog (7333^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13443239) (e := 1) <;> decide +kernel

private local instance witnessPrime7335 : Fact (Nat.Prime 13450589) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7335 :
    ¬ IsSquare ((Yamamura.truncatedLog (7335^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13450589) (e := 1) <;> decide +kernel

private local instance witnessPrime7337 : Fact (Nat.Prime 13457987) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7337 :
    ¬ IsSquare ((Yamamura.truncatedLog (7337^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13457987) (e := 1) <;> decide +kernel

private local instance witnessPrime7339 : Fact (Nat.Prime 13465259) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7339 :
    ¬ IsSquare ((Yamamura.truncatedLog (7339^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13465259) (e := 1) <;> decide +kernel

private local instance witnessPrime7341 : Fact (Nat.Prime 13472573) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7341 :
    ¬ IsSquare ((Yamamura.truncatedLog (7341^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13472573) (e := 1) <;> decide +kernel

private local instance witnessPrime7343 : Fact (Nat.Prime 13479913) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7343 :
    ¬ IsSquare ((Yamamura.truncatedLog (7343^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13479913) (e := 1) <;> decide +kernel

private local instance witnessPrime7345 : Fact (Nat.Prime 13487267) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7345 :
    ¬ IsSquare ((Yamamura.truncatedLog (7345^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13487267) (e := 1) <;> decide +kernel

private local instance witnessPrime7347 : Fact (Nat.Prime 13494619) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7347 :
    ¬ IsSquare ((Yamamura.truncatedLog (7347^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13494619) (e := 1) <;> decide +kernel

private local instance witnessPrime7349 : Fact (Nat.Prime 13502123) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7349 :
    ¬ IsSquare ((Yamamura.truncatedLog (7349^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13502123) (e := 1) <;> decide +kernel

private local instance witnessPrime7351 : Fact (Nat.Prime 13509317) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7351 :
    ¬ IsSquare ((Yamamura.truncatedLog (7351^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13509317) (e := 1) <;> decide +kernel

private local instance witnessPrime7353 : Fact (Nat.Prime 13516661) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7353 :
    ¬ IsSquare ((Yamamura.truncatedLog (7353^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13516661) (e := 1) <;> decide +kernel

private local instance witnessPrime7355 : Fact (Nat.Prime 13524011) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7355 :
    ¬ IsSquare ((Yamamura.truncatedLog (7355^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13524011) (e := 1) <;> decide +kernel

private local instance witnessPrime7357 : Fact (Nat.Prime 13531373) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7357 :
    ¬ IsSquare ((Yamamura.truncatedLog (7357^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13531373) (e := 1) <;> decide +kernel

private local instance witnessPrime7359 : Fact (Nat.Prime 13538731) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7359 :
    ¬ IsSquare ((Yamamura.truncatedLog (7359^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13538731) (e := 1) <;> decide +kernel

private local instance witnessPrime7361 : Fact (Nat.Prime 13546109) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7361 :
    ¬ IsSquare ((Yamamura.truncatedLog (7361^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13546109) (e := 1) <;> decide +kernel

private local instance witnessPrime7363 : Fact (Nat.Prime 13553447) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7363 :
    ¬ IsSquare ((Yamamura.truncatedLog (7363^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13553447) (e := 1) <;> decide +kernel

private local instance witnessPrime7365 : Fact (Nat.Prime 13560839) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7365 :
    ¬ IsSquare ((Yamamura.truncatedLog (7365^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13560839) (e := 1) <;> decide +kernel

private local instance witnessPrime7367 : Fact (Nat.Prime 13568197) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7367 :
    ¬ IsSquare ((Yamamura.truncatedLog (7367^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13568197) (e := 1) <;> decide +kernel

private local instance witnessPrime7369 : Fact (Nat.Prime 13575577) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7369 :
    ¬ IsSquare ((Yamamura.truncatedLog (7369^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13575577) (e := 1) <;> decide +kernel

private local instance witnessPrime7371 : Fact (Nat.Prime 13583021) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7371 :
    ¬ IsSquare ((Yamamura.truncatedLog (7371^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13583021) (e := 1) <;> decide +kernel

private local instance witnessPrime7373 : Fact (Nat.Prime 13590407) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7373 :
    ¬ IsSquare ((Yamamura.truncatedLog (7373^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13590407) (e := 1) <;> decide +kernel

private local instance witnessPrime7375 : Fact (Nat.Prime 13597657) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7375 :
    ¬ IsSquare ((Yamamura.truncatedLog (7375^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13597657) (e := 1) <;> decide +kernel

private local instance witnessPrime7377 : Fact (Nat.Prime 13605077) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7377 :
    ¬ IsSquare ((Yamamura.truncatedLog (7377^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13605077) (e := 1) <;> decide +kernel

private local instance witnessPrime7379 : Fact (Nat.Prime 13612453) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7379 :
    ¬ IsSquare ((Yamamura.truncatedLog (7379^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13612453) (e := 1) <;> decide +kernel

private local instance witnessPrime7381 : Fact (Nat.Prime 13619833) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree7381 :
    ¬ IsSquare ((Yamamura.truncatedLog (7381^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 13619833) (e := 1) <;> decide +kernel

private theorem roots3 : List.range' 7311 36 2 = [7311, 7313, 7315, 7317, 7319, 7321, 7323, 7325, 7327, 7329, 7331, 7333, 7335, 7337, 7339, 7341, 7343, 7345, 7347, 7349, 7351, 7353, 7355, 7357, 7359, 7361, 7363, 7365, 7367, 7369, 7371, 7373, 7375, 7377, 7379, 7381] := by decide +kernel

theorem shard3 (q : ℕ) (hq : Odd q) (hl : 7311≤q) (hh : q<7383) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' 7311 36 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-7311)/2,by omega,by omega⟩
  rw [roots3] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree7311
  · exact degree7313
  · exact degree7315
  · exact degree7317
  · exact degree7319
  · exact degree7321
  · exact degree7323
  · exact degree7325
  · exact degree7327
  · exact degree7329
  · exact degree7331
  · exact degree7333
  · exact degree7335
  · exact degree7337
  · exact degree7339
  · exact degree7341
  · exact degree7343
  · exact degree7345
  · exact degree7347
  · exact degree7349
  · exact degree7351
  · exact degree7353
  · exact degree7355
  · exact degree7357
  · exact degree7359
  · exact degree7361
  · exact degree7363
  · exact degree7365
  · exact degree7367
  · exact degree7369
  · exact degree7371
  · exact degree7373
  · exact degree7375
  · exact degree7377
  · exact degree7379
  · exact degree7381

end Yamamura.Research.HardDyadicOddSquareBlock

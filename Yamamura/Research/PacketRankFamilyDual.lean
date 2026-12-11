module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ZMod.Basic

public section

namespace Yamamura.PacketRankFamilyDual

/-- A character combination annihilating every possible low class and
detecting the measured product detects the high part for any actual
subset of the low primes. The low parities need not be determined. -/
theorem high_nontrivial {M ι : Type*} [AddCommMonoid M]
    (character : M →+ ZMod 2) (high : M) (low : ι → M) (s : Finset ι)
    (han : ∀ i ∈ s, character (low i) = 0)
    (hmeas : character (high + ∑ i ∈ s, low i) = 1) : high ≠ 0 := by
  intro hh
  rw [hh, zero_add, map_sum] at hmeas
  have hzero : ∑ i ∈ s, character (low i) = 0 := Finset.sum_eq_zero han
  rw [hzero] at hmeas
  exact zero_ne_one hmeas

/-- Packed dot product for finite certificate data: bit i denotes one
fixed character. All supplied vectors have fewer than 80 bits. -/
@[expose] def dot80 (a b : Nat) : Bool :=
  (List.range 80).foldl (fun s i => Bool.xor s (a.testBit i && b.testBit i)) false

@[expose] def checkMask (target : Nat) (low : List Nat) (dual : Nat) : Bool :=
  dot80 target dual && low.all (fun v => !(dot80 v dual))

end Yamamura.PacketRankFamilyDual

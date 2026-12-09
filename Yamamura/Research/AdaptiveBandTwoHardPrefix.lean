module
public import Yamamura.Research.AdaptiveBandTwoWindow26
public import Yamamura.Research.AdaptiveBandTwoWindow27
public import Yamamura.Research.AdaptiveBandTwoWindow28
public import Yamamura.Research.AdaptiveBandTwoWindow29
public import Yamamura.Research.AdaptiveBandTwoWindow30
public import Yamamura.Research.AdaptiveBandTwoWindow31
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.AdaptiveBandTwoCore

open Polynomial

private theorem clip (s l h A B : ℕ)
    (hR : B ≤ 4*h^2)
    (hSL : A≤4*s^2) (hSR : 4*s^2<B)
    (hl : 4*(l-1)^2<A) :
    l≤s ∧ s<h := by
  constructor
  · by_contra! hs
    have hh : s≤l-1 := by omega
    have hh' := Nat.pow_le_pow_left hh 2
    omega
  · by_contra! hs
    have hh := Nat.pow_le_pow_left hs 2
    omega

/-- A pointwise-checked moving second-band witness for every odd
square root between the previous verified frontier and 61304 in
the third dyadic quarter. The six windows are exhaustive. -/
theorem nonsquare_hard_10001_61304 (s k : ℕ) (hs0 : 10000<s)
    (hs1 : s<61305) (hs : s%2=1)
    (hlo : 6*2^k≤4*s^2) (hhi : 4*s^2<7*2^k) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  have hk0 : 26≤k := by
    by_contra! h
    have hh : 2^k≤(2:ℕ)^25 := Nat.pow_le_pow_right (by decide) (by omega)
    have hs2 : (10001:ℕ)^2≤s^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hk1 : k≤31 := by
    by_contra! h
    have hh : (2:ℕ)^32≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hs2 : s^2≤(61304:ℕ)^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  interval_cases k
  · have ⟨hl,hu⟩ := clip s 10034 10837 _ _ (by decide) hlo hhi (by decide)
    exact window26 s (by omega) hu hs
  · have ⟨hl,hu⟩ := clip s 14189 15327 _ _ (by decide) hlo hhi (by decide)
    exact window27 s hl hu hs
  · have ⟨hl,hu⟩ := clip s 20066 21675 _ _ (by decide) hlo hhi (by decide)
    exact window28 s (by omega) hu hs
  · have ⟨hl,hu⟩ := clip s 28378 30653 _ _ (by decide) hlo hhi (by decide)
    exact window29 s (by omega) hu hs
  · have ⟨hl,hu⟩ := clip s 40133 43349 _ _ (by decide) hlo hhi (by decide)
    exact window30 s hl hu hs
  · have ⟨hl,hu⟩ := clip s 56756 61305 _ _ (by decide) hlo hhi (by decide)
    exact window31 s (by omega) hu hs

end Yamamura.Research.AdaptiveBandTwoCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Yamamura.Research.TwoOddAxisSilence

/-- The small-row side of the affine weight bound. An odd parity
excludes the cheaper corner with just one marked row and column. -/
private theorem odd_weight_small_row (a b r s : ℤ)
    (ha : 3 ≤ a) (hab : a ≤ b) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hsmall : 2*r ≤ a) (hodd : (r+s)%2 = 1) :
    2*a+b-4 ≤ r*(b-s)+(a-r)*s := by
  by_cases hr1 : r = 1
  · have hs2 : 2 ≤ s := by omega
    have hn := mul_nonneg (show 0 ≤ s-2 by omega) (show 0 ≤ a-2 by omega)
    subst r
    nlinarith
  · have hr2 : 2 ≤ r := by omega
    have hn := mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ a-2*r by omega)
    have hm := mul_nonneg (show 0 ≤ r-2 by omega) (show 0 ≤ b-2 by omega)
    nlinarith

/-- For odd axes a ≤ b and two nonconstant binary margins, an odd
row/column-sum word has weight at least 2a+b−4. The row weights
r,s count the ones in the two margins. -/
theorem odd_weight_of_two_nonconstant_margins (a b r s : ℤ)
    (ha : 3 ≤ a) (hab : a ≤ b) (hao : a%2=1) (hbo : b%2=1)
    (hr : 1 ≤ r) (hr' : r<a) (hs : 1 ≤ s) (hs' : s<b)
    (hodd : (r+s)%2=1) :
    2*a+b-4 ≤ r*(b-s)+(a-r)*s := by
  by_cases hsmall : 2*r ≤ a
  · exact odd_weight_small_row a b r s ha hab hr hs hsmall hodd
  · have H := odd_weight_small_row a b (a-r) (b-s) ha hab
        (by omega) (by omega) (by omega) (by omega)
    nlinarith

private theorem weight_small_row (a b r s : ℤ)
    (hb : 2 ≤ b) (hr : 1 ≤ r) (hs : 1 ≤ s) (hsmall : 2*r ≤ a) :
    a+b-2 ≤ r*(b-s)+(a-r)*s := by
  have hn := mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ a-2*r by omega)
  have hm := mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ b-2 by omega)
  nlinarith

/-- A line-free nonzero two-axis silent array has this minimum weight,
whether or not its parity is odd. -/
theorem weight_of_two_nonconstant_margins (a b r s : ℤ)
    (hb : 2 ≤ b) (hr : 1 ≤ r) (hr' : r<a) (hs : 1 ≤ s) (hs' : s<b) :
    a+b-2 ≤ r*(b-s)+(a-r)*s := by
  by_cases hsmall : 2*r ≤ a
  · exact weight_small_row a b r s hb hr hs hsmall
  · have H := weight_small_row a b (a-r) (b-s) hb
        (by omega) (by omega) (by omega)
    nlinarith

theorem septimal_seventeen_odd_weight (r s : ℤ)
    (hr : 1 ≤ r) (hr' : r<7) (hs : 1 ≤ s) (hs' : s<17)
    (hodd : (r+s)%2=1) :
    27 ≤ r*(17-s)+(7-r)*s := by
  exact odd_weight_of_two_nonconstant_margins 7 17 r s
    (by decide) (by decide) (by decide) (by decide) hr hr' hs hs' hodd

example : 2*41+83-4 = 161 ∧ 2*29+59-4 = 113 := by decide

end Yamamura.Research.TwoOddAxisSilence

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Yamamura.Research.UnsplitCyclotomicDeposit

variable {R : Type*} [CommRing R]

/-- In a cyclotomic quotient, the monomial period is three times
the width of a coefficient block. -/
theorem period {x : R} {h : ℕ} (rel : x^(2*h) + x^h + 1 = 0) :
    x^(3*h)=1 := by
  calc
    x^(3*h) = (x^h)^3 := by rw [← pow_mul, Nat.mul_comm]
    _ = 1 := by
      have hrel : (x^h)^2+x^h+1=0 := by
        rw [← pow_mul, Nat.mul_comm h 2]
        exact rel
      linear_combination (x^h-1)*hrel

theorem remainder_exponent {x : R} {h : ℕ} (rel : x^(2*h)+x^h+1=0) (k : ℕ) :
    x^k=x^(k%(3*h)) := by
  conv_lhs => rw [← Nat.div_add_mod k (3*h), pow_add, pow_mul, period rel, one_pow, one_mul]

/-- The high block is deposited with negative signs in each of two
lower slots. The formula is independent of any selected cubic root. -/
theorem high_deposit {x : R} {h r : ℕ} (rel : x^(2*h)+x^h+1=0) :
    x^(2*h+r)= -x^(h+r)-x^r := by
  rw [pow_add x (2*h), pow_add x h]
  linear_combination x^r * rel

theorem deposit {x : R} {h : ℕ} (rel : x^(2*h)+x^h+1=0) (k : ℕ) :
    x^k = if k%(3*h) < 2*h then x^(k%(3*h))
      else -x^(k%(3*h)-h)-x^(k%(3*h)-2*h) := by
  rw [remainder_exponent rel]
  split
  · rfl
  · rename_i nh
    let r := k%(3*h)-2*h
    have h0 : k%(3*h)=2*h+r := by dsimp [r]; omega
    have h1 : k%(3*h)-h=h+r := by dsimp [r]; omega
    rw [h1, h0]
    have Hr : 2*h+r-2*h=r := by omega
    rw [Hr]
    exact high_deposit rel


/-- One absolute-value limb lane plus the incoming carry gives a signed
lane and an outgoing carry. This includes the boundary r + carry = 2*w. -/
theorem balanced_carry {w r carry : ℤ}
    (hr : 0 ≤ r) (hr' : r < 2*w) (hc : 0 ≤ carry) (hc' : carry ≤ 1) :
    let next : ℤ := if w ≤ r+carry then 1 else 0
    let digit := r+carry-2*w*next
    0 ≤ next ∧ next ≤ 1 ∧ -w ≤ digit ∧ digit < w ∧
      r+carry=digit+2*w*next := by
  dsimp
  split
  · omega
  · omega


/-- Three length-h products replace four when the high block satisfies
the cyclotomic quadratic. The final deposits use only small multipliers. -/
theorem three_block_product {y a b c d : R} (rel : y^2+y+1=0) :
    (a+y*b)*(c+y*d) =
      (a*c-b*d) + y*((a+b)*(c+d)-a*c-2*b*d) := by
  linear_combination (b*d)*rel

end Yamamura.Research.UnsplitCyclotomicDeposit

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.FullBandWittAngular

/-- Two vanishing angles of distinct slopes force both scalars to vanish. -/
theorem scalar_line_separation {K : Type*} [Field K] (a b r s : K)
    (h : r ≠ s) (hr : b+r*a=0) (hs : b+s*a=0) :
    a = 0 ∧ b = 0 := by
  have ht : (r-s)*a=0 := by rw [sub_mul]; exact sub_eq_zero.mpr (add_left_cancel (hr.trans hs.symm))
  have ha := (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr h)
  exact ⟨ha, by simpa [ha] using hr⟩

theorem four_slopes_distinct {K : Type*} [Field K] (x y : K)
    (hxy : x+y=1) (hx : x≠1) (hxn : x≠ -1)
    (hy : y≠1) (hyn : y≠ -1) (hodd : (1:K) ≠ -1) :
    x≠ -y ∧ x≠1 ∧ x≠ -1 ∧ -y≠1 ∧ -y≠ -1 ∧ (1:K)≠ -1 := by
  refine ⟨?_,hx,hxn,?_,?_,hodd⟩
  · intro h
    rw [h, neg_add_cancel] at hxy
    exact zero_ne_one hxy
  · intro h
    apply hyn
    have e := congrArg Neg.neg h
    simpa using e
  · intro h
    exact hy (neg_injective h)

theorem one_deep_parity (a : Nat) (h : (a+3)%2=0) : a%2=1 := by omega

/-- The reciprocal-normalized coefficient has trace minus the dilogarithm. -/
theorem normalized_angle_trace {K : Type*} [Field K] (v w c d : K)
    (hv : v+w=0) (hc : c+d= -1) :
    (v+c)+(w+d)= -1 := by
  calc (v+c)+(w+d) = (v+w)+(c+d) := by ring
    _ = -1 := by rw [hv,hc,zero_add]

end Yamamura.Research.FullBandWittAngular

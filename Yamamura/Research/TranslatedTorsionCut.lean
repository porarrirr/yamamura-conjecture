module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.TranslatedTorsionCut

section Trace

variable {R : Type*} [CommRing R]

def tracePair (t : R) : ℕ → R × R
  | 0 => (2, 1)
  | j+1 =>
    let q := tracePair t j
    (q.2, q.2 - t*q.1)

theorem tracePair_eq (x y : R) (hs : x+y=1) (j : ℕ) :
    tracePair (x*y) j = (x^j+y^j, x^(j+1)+y^(j+1)) := by
  induction j with
  | zero => simp [tracePair, hs]; ring
  | succ j ih =>
    rw [tracePair, ih]
    congr 1
    simp only [pow_succ' x (j+1), pow_succ' y (j+1)]
    have h := congrArg (fun z : R ↦ z*(x^(j+1)+y^(j+1))) hs
    simp only [one_mul] at h
    linear_combination -h

/-- In odd characteristic the removed trace 1 never occurs for odd torsion. -/
theorem trace_ne_one_of_odd_torsion (x y : R) (hs : x+y=1)
    (n : ℕ) (hn : Odd n) (hx : x^n=1) (hodd : (-1 : R) ≠ 1) :
    x*y ≠ 1 := by
  intro ht
  have hq : x^2-x+1=0 := by
    linear_combination x*hs-ht
  have hc : x^3 = -1 := by
    linear_combination (x+1)*hq
  have h := congrArg (fun z : R ↦ z^n) hc
  rw [← pow_mul, Nat.mul_comm 3 n, pow_mul, hx, one_pow, hn.neg_one_pow] at h
  exact hodd h.symm

/-- Reduction in characteristic two kills the power-of-two trace
obstruction before the integer resultant is taken. -/
theorem two_power_on_sum_one {K : Type*} [CommRing K] [CharP K 2]
    (x y : K) (hs : x+y=1) (j : ℕ) :
    x^(2^j)+y^(2^j)=1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← add_pow_char_pow, hs, one_pow]

end Trace

section Signed

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Positive remainder: the translated orbit stays on the sum-one line
under the small positive power. -/
theorem positive_remainder (x y : F) (hs : x+y=1) (n m e : ℕ)
    (hx : x^n=1) (hy : y^n=1) (h : p=m*n+e) :
    x^e+y^e=1 ∧ (x*y)^p=(x*y)^e := by
  have xp : x^p=x^e := by rw [h, pow_add, Nat.mul_comm m n, pow_mul, hx, one_pow, one_mul]
  have yp : y^p=y^e := by rw [h, pow_add, Nat.mul_comm m n, pow_mul, hy, one_pow, one_mul]
  refine ⟨?_, ?_⟩
  · rw [← xp, ← yp, ← add_pow_char, hs, one_pow]
  · simp only [mul_pow, xp, yp]

/-- Negative remainder: multiply the sum-one Frobenius relation by the
product power. This avoids division, even in the field proof. -/
theorem negative_remainder (x y : F) (hs : x+y=1) (n m e : ℕ)
    (hx : x^n=1) (hy : y^n=1) (h : p+e=m*n) :
    x^e+y^e=(x*y)^e ∧ (x*y)^p*(x*y)^e=1 := by
  have xp : x^p*x^e=1 := by rw [← pow_add, h, Nat.mul_comm m n, pow_mul, hx, one_pow]
  have yp : y^p*y^e=1 := by rw [← pow_add, h, Nat.mul_comm m n, pow_mul, hy, one_pow]
  have hp : x^p+y^p=1 := by rw [← add_pow_char, hs, one_pow]
  refine ⟨?_, ?_⟩
  · rw [mul_pow]
    linear_combination (x^e*y^e)*hp-y^e*xp-x^e*yp
  · rw [← pow_add, mul_pow, pow_add, pow_add, xp, yp, mul_one]

/-- Gap two has no translated torsion pairs at all (including a self pair). -/
theorem gap_two_no_pair (x y : F) (hs : x+y=1) (n : ℕ) (hn : n≠0) (h : p=n+2)
    (hx : x^n=1) (hy : y^n=1) (h2 : (2 : F) ≠ 0) : False := by
  have hpow := (positive_remainder x y hs n 1 2 hx hy (by simpa using h)).1
  have hprod : (2 : F)*(x*y)=0 := by
    linear_combination (x+y+1)*hs - hpow
  have hnz : ∀ z : F, z^n=1 → z≠0 := by
    intro z hz hzero
    subst z
    simp [zero_pow hn] at hz
  exact (mul_ne_zero h2 (mul_ne_zero (hnz x hx) (hnz y hy))) hprod

/-- At gap four every translated torsion pair is the self pair, so the
translated Möbius orbit has no proper off-diagonal pair. -/
theorem gap_four_only_center (x y : F) (hs : x+y=1) (n : ℕ) (hn : n≠0)
    (h : p=n+4) (hx : x^n=1) (hy : y^n=1) (h2 : (2 : F) ≠ 0) :
    x=y := by
  have hpow := (positive_remainder x y hs n 1 4 hx hy (by simpa using h)).1
  have hprod0 : (x*y)^n=1 := by rw [mul_pow, hx, hy, one_mul]
  have hnz : x*y≠0 := by
    intro hzero
    rw [hzero, zero_pow hn] at hprod0
    exact zero_ne_one hprod0
  have hp : (2 : F)*(x*y)*(x*y-2)=0 := by
    linear_combination hpow-((x+y+1)*((x+y)^2+1)-4*x*y*(x+y+1))*hs
  have hxy : x*y=2 := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero h2 hnz))
  have hf := (positive_remainder x y hs n 1 4 hx hy (by simpa using h)).2
  rw [hxy] at hf
  have h7 : (7 : F)=0 := by
    have hfp : (2 : F)^p=2 := by
      calc
        (2 : F)^p = (1+1 : F)^p := by norm_num
        _ = 2 := by rw [add_pow_char, one_pow]; norm_num
    rw [hfp] at hf
    have h14 : (2 : F)*7=0 := by linear_combination -hf
    exact (mul_eq_zero.mp h14).resolve_left h2
  have hsq : (x-y)^2=0 := by
    linear_combination (x+y+1)*hs - 4*hxy - h7
  apply sub_eq_zero.mp
  by_contra hz
  exact pow_ne_zero 2 hz hsq

/-- A Frobenius power fixes one member of a translated pair exactly
when it fixes the other, independently of the conductors. -/
theorem frobenius_fixed_iff (x y : F) (hs : x+y=1) (j : ℕ) :
    x^(p^j)=x ↔ y^(p^j)=y := by
  have h : x^(p^j)+y^(p^j)=1 := by rw [← add_pow_char_pow, hs, one_pow]
  constructor
  · intro hx
    linear_combination h-hx-hs
  · intro hy
    linear_combination h-hy-hs

/-- Squaring in a Frobenius subgroup excludes translated pairs. -/
theorem frobenius_square_cut (x y : F) (hs : x+y=1) (j : ℕ)
    (hx : x^(p^j)=x^2) (hy : y^(p^j)=y^2)
    (hnx : x≠0) (hny : y≠0) (h2 : (2 : F)≠0) : False := by
  have h : x^(p^j)+y^(p^j)=1 := by rw [← add_pow_char_pow, hs, one_pow]
  rw [hx,hy] at h
  have hzero : (2:F)*(x*y)=0 := by linear_combination (x+y+1)*hs -h
  exact (mul_ne_zero h2 (mul_ne_zero hnx hny)) hzero

/-- Different small power actions are also useful: a square on one
conductor and cube on the other force the degenerate endpoints. -/
theorem frobenius_mixed_two_three_cut (x y : F) (hs : x+y=1) (j : ℕ)
    (hx : x^(p^j)=x^2) (hy : y^(p^j)=y^3)
    (hnx : x≠0) (hny : y≠0) (h2 : (2 : F)≠0) : False := by
  have h : x^(p^j)+y^(p^j)=1 := by rw [← add_pow_char_pow, hs, one_pow]
  rw [hx,hy] at h
  have hyx : y=1-x := by linear_combination hs
  rw [hyx] at h
  have hfac : x*((x-1)*(x-3))=0 := by linear_combination -h
  have hcases := (mul_eq_zero.mp hfac).resolve_left hnx
  rcases mul_eq_zero.mp hcases with h1 | h3
  · rw [sub_eq_zero.mp h1, sub_self] at hyx
    exact hny hyx
  · have hn3 := sub_eq_zero.mp h3
    rw [hn3] at hx
    have hp3 : (3:F)^(p^j)=3 := by
      calc
        (3:F)^(p^j) = ((1+1)+1 : F)^(p^j) := by norm_num
        _ = 3 := by rw [add_pow_char_pow, add_pow_char_pow, one_pow]; norm_num
    rw [hp3] at hx
    have h6 : (2:F)*3=0 := by linear_combination -hx
    exact hnx (hn3.trans ((mul_eq_zero.mp h6).resolve_left h2))

end Signed

end Yamamura.Research.TranslatedTorsionCut

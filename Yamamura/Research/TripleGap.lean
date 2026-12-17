module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A gap for square quotients of the sixth cyclotomic polynomial at powers of two

The norm-one equation with discriminant parameter 3(3a²+1) has a small
solution of second coordinate 2a. At every doubling the new second
coordinate acquires exactly one factor of two. A determinant argument
makes it the least positive coordinate with that divisibility.
-/

public section
namespace Yamamura.Research.TripleGap

private def leastAt (D : ℤ) (t : ℕ) (e f : ℤ) : Prop :=
  0 < e ∧ 0 < f ∧ e^2 = 1 + D*f^2 ∧
  (∃ u : ℤ, f = 2^t*u ∧ u % 2 = 1) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → x^2 = 1 + D*y^2 → 2^t ∣ y → f ≤ y

private lemma first (a : ℤ) (ha : 1 ≤ a) (ho : a % 2 = 1) :
    leastAt (3*(3*a^2+1)) 1 (6*a^2+1) (2*a) := by
  refine ⟨by positivity, by positivity, by ring, ⟨a, by ring, ho⟩, ?_⟩
  intro x y hx hy he _
  have h : 3*a*y < x := by
    by_contra! hl
    nlinarith [sq_le_sq' (by linarith [mul_pos (show 0 < 3*a by omega) hy]) hl]
  have hh : 3*a*y+1 ≤ x := by omega
  have hh' := mul_self_le_mul_self (by positivity) hh
  by_contra! ht
  nlinarith [mul_pos (sub_pos.mpr ht) hy]

private lemma step {D e f : ℤ} {t : ℕ} (hD : 1 ≤ D) (ht : 1 ≤ t)
    (h : leastAt D t e f) :
    leastAt D (t+1) (e^2 + D*f^2) (2*e*f) := by
  obtain ⟨he,hf,hn,⟨u,hu,huo⟩,hmin⟩ := h
  have hf2 : 2 ∣ f := by
    rw [hu]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have heo : e % 2 = 1 := by
    have h2 : 2 ∣ e^2-1 := by
      rw [hn, add_comm, add_sub_cancel_right]
      exact dvd_mul_of_dvd_right (dvd_trans hf2 (dvd_pow_self _ (by decide))) _
    have he' := congrArg (fun z : ℤ => z % 2) (show e^2 = e*e from pow_two e)
    change e^2%2 = e*e%2 at he'
    rw [Int.mul_emod] at he'
    by_cases hz : e % 2 = 0
    · rw [hz] at he'; omega
    omega
  refine ⟨by positivity, by positivity, ?_, ⟨e*u, ?_, ?_⟩, ?_⟩
  · linear_combination (e^2 - D*f^2 + 1) * hn
  · rw [hu, pow_succ]; ring
  · rw [Int.mul_emod,heo,huo]; decide
  intro x y hx hy hxy hd
  have hy' : 2^t ∣ y := dvd_trans (pow_dvd_pow _ (Nat.le_succ t)) hd
  have hlt : f < y := by
    refine lt_of_le_of_ne (hmin x y hx hy hxy hy') ?_
    intro hfy
    rw [← hfy, hu, pow_succ] at hd
    have ht' : (2:ℤ)^t ≠ 0 := by positivity
    have : 2 ∣ u := (mul_dvd_mul_iff_left ht').mp hd
    omega
  have hid : (e*y-x*f)*(e*y+x*f) = y^2-f^2 := by
    linear_combination y^2 * hn - f^2 * hxy
  have hpos : 0 < e*y-x*f := by
    by_contra! hh
    have hle := mul_nonpos_of_nonpos_of_nonneg hh (by positivity : 0 ≤ e*y+x*f)
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hy hf)]
  have hdiv : 2^t ∣ e*y-x*f :=
    dvd_sub (dvd_mul_of_dvd_right hy' _) (dvd_mul_of_dvd_right ⟨u,hu⟩ _)
  have hxx : 0 < x*e-D*y*f := by
    have h6 : (x*e-D*y*f)*x = e + D*y*(e*y-x*f) := by
      linear_combination e*hxy
    apply pos_of_mul_pos_left _ hx.le
    rw [h6]; positivity
  have hnorm : (x*e-D*y*f)^2 = 1 + D*(e*y-x*f)^2 := by
    linear_combination (e^2-D*f^2)*hxy + hn
  have hdif := hmin _ _ hxx hpos hnorm hdiv
  have hge : e ≤ x*e-D*y*f := by
    have hbound : f*f ≤ (e*y-x*f)*(e*y-x*f) := mul_self_le_mul_self hf.le hdif
    have := mul_le_mul_of_nonneg_left hbound (by omega : 0 ≤ D)
    nlinarith
  have ident : y = e*(e*y-x*f)+f*(x*e-D*y*f) := by
    linear_combination -y*hn
  nlinarith [mul_le_mul_of_nonneg_left hdif he.le, mul_le_mul_of_nonneg_left hge hf.le]

private theorem norm_bound {a : ℤ} (ha : 1 ≤ a) (ho : a % 2 = 1) (j : ℕ) :
    ∃ e f : ℤ, leastAt (3*(3*a^2+1)) (j+1) e f ∧ (2*a)^(2^j) ≤ f := by
  induction j with
  | zero => exact ⟨_,_,first a ha ho,by simp⟩
  | succ j ih =>
    obtain ⟨e,f,h,hf⟩ := ih
    have he := h.1
    have hfp := h.2.1
    have hn := h.2.2.1
    have hh : f ≤ e := by nlinarith [sq_nonneg (a*f)]
    refine ⟨_,_,step (by nlinarith) (by omega) h, ?_⟩
    rw [pow_succ 2 j, pow_mul, sq]
    exact le_trans (mul_self_le_mul_self (by positivity) hf)
      (mul_le_mul_of_nonneg_right (by omega) hfp.le)

private lemma parity_split (v : ℤ) (j : ℕ) (h : (2:ℤ)^(j+2) ∣ v^2-1) :
    (2:ℤ)^(j+1) ∣ v-1 ∨ (2:ℤ)^(j+1) ∣ v+1 := by
  have h4 : 4 ∣ v^2-1 := dvd_trans (show (4:ℤ) ∣ 2^(j+2) by
    rw [pow_add, mul_comm]; exact dvd_mul_right _ _) h
  have hmod : v%4 = 1 ∨ v%4 = 3 := by
    rw [sq] at h4
    have hv : v*v%4 = 1 := by omega
    rw [Int.mul_emod] at hv
    have hcases : v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 := by omega
    rcases hcases with h0|h0|h0|h0 <;> rw [h0] at hv <;> omega
  have cancel (x y : ℤ) (hx : x%4 = 2) (hd : (2:ℤ)^(j+2) ∣ x*y) :
      (2:ℤ)^(j+1) ∣ y := by
    have he : x = 2*(x/2) := by omega
    have ho : Odd (x/2) := ⟨x/4, by omega⟩
    rw [pow_succ, mul_comm _ (2:ℤ), he, mul_assoc] at hd
    have hd' := (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hd
    have hc : IsCoprime (2:ℤ) (x/2) := by
      obtain ⟨t,ht⟩ := ho
      exact ⟨-t,1,by rw [ht]; ring⟩
    exact (hc.pow_left (m := j+1)).dvd_of_dvd_mul_left hd'
  rcases hmod with h1|h3
  · left; exact cancel (v+1) _ (by omega) (by rwa [show (v+1)*(v-1)=v^2-1 by ring])
  · right; exact cancel (v-1) _ (by omega) (by rwa [show (v-1)*(v+1)=v^2-1 by ring])

private lemma coordinate {h : ℕ} (ho : Odd h) :
    ∃ a : ℤ, 3*a = 2*(2:ℤ)^h-1 := by
  have hd : 3 ∣ (2:ℤ)^h+1 := by
    simpa using ho.add_dvd_pow_add_pow (2:ℤ) 1
  obtain ⟨z,hz⟩ := hd
  exact ⟨2*z-1,by linarith⟩

private lemma large {a b v : ℤ} {j : ℕ} (ha : 1 ≤ a) (hodd : a % 2 = 1)
    (hb : a < b) (he : 3*b^2+1 = (3*a^2+1)*v^2)
    (hd : (2:ℤ)^(j+1) ∣ b-a*v) :
    (2*a)^(2^j) < 2*b := by
  have hsq : (a*v)^2 < b^2 := by
    by_contra! ht
    have hv : v^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg a)]
  have hu : 0 < b-a*v := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ b) (by linarith : b ≤ a*v)]
  have hl : b-a*v < 2*b := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ b) (by linarith : b ≤ -(a*v))]
  let x := (3*a^2+1)*v - 3*a*b
  have hn : |x|^2 = 1 + 3*(3*a^2+1)*(b-a*v)^2 := by
    rw [sq_abs]
    unfold x
    linear_combination -he
  have hx : 0 < |x| := by
    by_contra! ht
    rw [le_antisymm ht (abs_nonneg _)] at hn
    nlinarith [mul_nonneg (by positivity : 0 ≤ 3*(3*a^2+1)) (sq_nonneg (b-a*v))]
  obtain ⟨e,f,h,hf⟩ := norm_bound ha hodd j
  exact lt_of_le_of_lt (hf.trans (h.2.2.2.2 _ _ hx hu hn hd)) hl

/-- The two arguments may have arbitrary odd parts and need not be
powers of a common base. -/
theorem dyadic_gap {h : ℕ} {x y v : ℤ} (hh : 3 ≤ h) (hl : 2 ≤ x) (hlt : x < y)
    (hx : (2:ℤ)^h ∣ x) (hy : (2:ℤ)^h ∣ y) (ha3 : 3 ∣ 2*x-1) (hb3 : 3 ∣ 2*y-1)
    (eq : y^2-y+1 = (x^2-x+1)*v^2) : x^(2^(h-2)) < 2*y := by
  obtain ⟨a,ha'⟩ := ha3
  obtain ⟨b,hb'⟩ := hb3
  have ha := ha'.symm
  have hb := hb'.symm
  have hap : 1 ≤ a := by omega
  have hbp : a < b := by omega
  have hao : a%2=1 := by omega
  have he : 3*b^2+1 = (3*a^2+1)*v^2 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination 4*eq + (3*b+2*y-1)*hb - (3*a+2*x-1)*v^2*ha
  let j := h-2
  have hj : j+2 = h := by unfold j; omega
  have hd : (2:ℤ)^(j+1) ∣ b-a := by
    have hc : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
    apply (hc.pow_left (m := j+1)).dvd_of_dvd_mul_left
    rw [mul_sub,hb,ha]
    have h' : j+1 ≤ h := by omega
    rw [show (2:ℤ)*y-1-(2*x-1) = 2*(y-x) by ring]
    have hm := pow_dvd_pow (2:ℤ) h'
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_trans hm hy) (dvd_trans hm hx)) _
  have hv : (2:ℤ)^(j+2) ∣ v^2-1 := by
    rw [hj]
    have cl : (2:ℤ)^h ∣ y^2-y := dvd_sub (dvd_trans hy (dvd_pow_self _ (by decide))) hy
    have cr : (2:ℤ)^h ∣ x^2-x := dvd_sub (dvd_trans hx (dvd_pow_self _ (by decide))) hx
    rw [show v^2-1 = (y^2-y)-(x^2-x)*v^2 by linear_combination -eq]
    exact dvd_sub cl (dvd_mul_of_dvd_left cr _)
  have hlt : (2*a)^(2^j) < 2*b := by
    rcases parity_split v j hv with h|h
    · apply large hap hao hbp he
      rw [show b-a*v = (b-a)-a*(v-1) by ring]
      exact dvd_sub hd (dvd_mul_of_dvd_right h _)
    · apply large (v := -v) hap hao hbp (by rwa [neg_sq])
      rw [show b-a*(-v) = (b-a)+a*(v+1) by ring]
      exact dvd_add hd (dvd_mul_of_dvd_right h _)
  have hs : x ≤ 2*a := by omega
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by omega) hs (2^j)) (by omega)

/-- For h and k odd the quotient Φ₆(2^k) / Φ₆(2^h) cannot be an integer
square throughout this exponential range. Divisibility of k by h is unnecessary. -/
theorem gap {h k : ℕ} (hh : 3 ≤ h) (ho : Odd h) (ko : Odd k) (hk : h < k)
    (hu : k < h * 2^(h-2)) {v : ℤ}
    (eq : (2:ℤ)^(2*k) - 2^k + 1 = ((2:ℤ)^(2*h) - 2^h + 1)*v^2) : False := by
  obtain ⟨a,ha⟩ := coordinate ho
  obtain ⟨b,hb⟩ := coordinate ko
  have hl : (2:ℤ)^3 ≤ 2^h := pow_le_pow_right₀ (by decide) hh
  have hx : (2:ℤ)^h < 2^k := pow_lt_pow_right₀ (by decide) hk
  rw [mul_comm 2 k,pow_mul,mul_comm 2 h,pow_mul] at eq
  have ht := dyadic_gap hh (by norm_num at hl; omega : 2 ≤ (2:ℤ)^h) hx
    (dvd_refl _) (pow_dvd_pow _ hk.le) ⟨a,ha.symm⟩ ⟨b,hb.symm⟩ eq
  have hh' : (2:ℤ)^(k+1) ≤ 2^(h*2^(h-2)) := pow_le_pow_right₀ (by decide) hu
  rw [pow_succ, pow_mul] at hh'
  omega

end Yamamura.Research.TripleGap

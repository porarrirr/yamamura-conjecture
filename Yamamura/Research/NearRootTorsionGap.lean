import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Yamamura.Research.NearRootTorsionGap

theorem sorted_prime_product {a b c d : ℕ} (ha : a.Prime) (_hb : b.Prime)
    (hc : c.Prime) (hd : d.Prime) (hab : a ≤ b) (hcd : c ≤ d)
    (he : a*b=c*d) : a=c ∧ b=d := by
  have hadvd : a ∣ c*d := he ▸ (dvd_mul_right a b)
  rcases ha.dvd_mul.mp hadvd with hac | had
  · have h : a=c := (Nat.prime_dvd_prime_iff_eq ha hc).mp hac
    subst c
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos he⟩
  · have h : a=d := (Nat.prime_dvd_prime_iff_eq ha hd).mp had
    subst d
    have hbc : b=c := Nat.eq_of_mul_eq_mul_left ha.pos (by simpa [Nat.mul_comm c a] using he)
    omega

theorem narrow_interval_mod_inj {L U m x y : ℕ} (hspan : U-L < m)
    (hx₀ : L ≤ x) (hx₁ : x ≤ U) (hy₀ : L ≤ y) (hy₁ : y ≤ U)
    (h : x ≡ y [MOD m]) : x=y := by
  rcases le_total x y with hxy | hyx
  · have hd : m ∣ y-x := h.dvd'
    have hz := Nat.eq_zero_of_dvd_of_lt hd (by omega : y-x<m)
    omega
  · have hd : m ∣ x-y := h.symm.dvd'
    have hz := Nat.eq_zero_of_dvd_of_lt hd (by omega : x-y<m)
    omega

/-- Prime products inject into controlling residue classes when the interval
    for their *products* is narrower than one full period. -/
theorem residue_pair_budget (S : Finset (ℕ × ℕ)) (R : Finset ℕ) (L U m : ℕ)
    (hspan : U-L < m)
    (hS : ∀ z ∈ S, z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
      L ≤ z.1*z.2 ∧ z.1*z.2 ≤ U ∧ (z.1*z.2)%m ∈ R) :
    S.card ≤ R.card := by
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1*z.2)%m)
  · intro z hz
    exact (hS z hz).2.2.2.2.2
  · intro z hz w hw he
    obtain ⟨hz₁, hz₂, hzo, hzL, hzU, -⟩ := hS z hz
    obtain ⟨hw₁, hw₂, hwo, hwL, hwU, -⟩ := hS w hw
    have h := sorted_prime_product hz₁ hz₂ hw₁ hw₂ hzo hwo
      (narrow_interval_mod_inj hspan hzL hzU hwL hwU he)
    exact Prod.ext h.1 h.2

/-- The torsion conductor dividing a²q places every root on the simultaneous
    divided Frobenius graph, without selecting an individual a-th root of unity. -/
theorem lower_packet_frobenius {G : Type*} [Monoid G] (x : G)
    (a q h p : ℕ) (hp : p=a*q+h) (ht : x^(a^2*q)=1) :
    (x^p)^a = (x^h)^a := by
  rw [← pow_mul, ← pow_mul, hp]
  have he : (a*q+h)*a = a^2*q+h*a := by ring
  rw [he, pow_add, ht, one_mul]

theorem order_divides_residue_degree {G : Type*} [Monoid G] (x : G)
    (q p f : ℕ) (hord : q ∣ orderOf x) (h : x^(p^f-1)=1) :
    q ∣ p^f-1 :=
  dvd_trans hord (orderOf_dvd_of_pow_eq_one h)

/-- The simultaneous-graph dimension budget after reducing Z^a=X^(ha). -/
theorem simultaneous_budget (A B M a t h : ℕ)
    (hM : 4*a*M ≤ B^2) (hA : t*B+(h+1)*(B+M) ≤ A) (hPos : 0 < A*B) :
    a*M*(A+t*B+(h+1)*(B+M)) < A*B*B := by
  have hL : a*M*(A+t*B+(h+1)*(B+M)) ≤ (a*M)*(2*A) :=
    Nat.mul_le_mul_left _ (by omega)
  have hR := Nat.mul_le_mul_left A hM
  have hB : 0 < B := by
    by_contra! hh
    have : B=0 := by omega
    simp [this] at hPos
  have hp : 0 < A*B*B := Nat.mul_pos hPos hB
  nlinarith

theorem threshold_margin (κ ε : ℚ) (h : 181/200+ε ≤ κ) :
    ((2/3 : ℚ)+(21/40)/3+(2/3)*(1-κ)) - κ ≤ -(5/3)*ε := by
  linarith

theorem second_term_margin (κ ε : ℚ) (hε : 0 ≤ ε) (h : 181/200+ε ≤ κ) :
    (1-κ)+(1+21/40)/2-κ ≤ -(5/3)*ε := by
  linarith

/-- Exact ring arithmetic after folding the true pF coefficients by order 3. -/
theorem order_three_lift_arithmetic :
    (313 : ℕ)^3 % 32761 = 1 ∧
      (181+31424+9640*313+22188*313^2 : ℕ) % 32761 = 181*73 ∧
      (2-27225 : ℤ) % 2 = 1 := by norm_num

end Yamamura.Research.NearRootTorsionGap

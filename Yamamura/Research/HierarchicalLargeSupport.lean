module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Primality.Lucas

@[expose] public section

namespace Yamamura.Research.HierarchicalLargeSupport

theorem common_band_two {N n P p : ℕ}
    (h₁ : 6*N ≤ 4*n) (h₂ : 4*n < 7*N)
    (h₃ : 3*N ≤ 5*P) (h₄ : 10*P ≤ 7*N) (hp : 3 ≤ p) :
    2*P ≤ n ∧ n < 3*P ∧ 3*P ≤ p*P := by
  exact ⟨by omega, by omega, Nat.mul_le_mul_right P hp⟩

def budget (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => budget L k+L^k

theorem geometric_budget (L k : ℕ) (hL : 1 ≤ L) :
    (L-1)*budget L k + 1 = L^k := by
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    have hs : L-1+1=L := by omega
    calc
      (L-1)*budget L (k+1)+1 =
          ((L-1)*budget L k+1)+(L-1)*L^k := by
        rw [budget]
        ring
      _ = (L-1+1)*L^k := by rw [ih]; ring
      _ = L^(k+1) := by rw [hs, pow_succ, mul_comm]

theorem negative_exponent_factor {F : Type*} [Field F]
    (x y : F) (hx : x ≠ 1) (hy : y ≠ 0) :
    (y⁻¹-1)/(x-1) = (-y⁻¹)*((y-1)/(x-1)) := by
  field_simp
  ring

theorem exponent_representatives {F : Type*} [Field F] (h : (-2 : F) ≠ 1) :
    (((-2 : F)^1-1)/((-2 : F)-1) = 1) ∧
      (((-2 : F)^2-1)/((-2 : F)-1) = -1) ∧
      (((-2 : F)^4-1)/((-2 : F)-1) = -5) := by
  have h' : (-2 : F)-1 ≠ 0 := sub_ne_zero.mpr h
  constructor
  · simp [h']
  constructor <;> field_simp <;> ring

theorem square_of_signed_shift (a : ℤ) (H : a=1 ∨ a= -1 ∨ a=2 ∨ a= -2) :
    a^2=1 ∨ a^2=4 := by rcases H with rfl | rfl | rfl | rfl <;> decide

theorem prescribe_row {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (A : X → Bool) (J : Bool) :
    ∃ c : X → ℤ,
      (∀ x, c x = 1 ∨ c x = -1 ∨ c x = 2 ∨ c x = -2) ∧
      (∀ x, (if c x = -1 ∨ c x = 2 then true else false) = A x) ∧
      (∀ x, (c x)^2 = (if x=x₀ ∧ J=true then 4 else 1)) := by
  let c : X → ℤ := fun x =>
    if x=x₀ ∧ J=true then if A x then 2 else -2 else if A x then -1 else 1
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x=x₀ ∧ J=true <;> cases hc : A x <;> simp [c,h,hc]
  · intro x
    by_cases h : x=x₀ ∧ J=true
    · obtain ⟨rfl,hj⟩ := h
      cases hc : A x <;> simp [c,hj,hc]
    · cases hc : A x <;> simp [c,h,hc]
  · intro x
    by_cases h : x=x₀ ∧ J=true <;> cases hc : A x <;> simp [c,h,hc]

theorem rail_crt {m n : ℕ} (hc : m.Coprime n) :
    ∃ _e : ZMod (m*n) ≃+* ZMod m × ZMod n, True :=
  ⟨ZMod.chineseRemainder hc,trivial⟩

theorem sample_four_signs :
    (-1 : ZMod 59)^29= -1 ∧
    (-5 : ZMod 59)^29= -1 ∧
    (15 : ZMod 59)^29=1 := by
  constructor
  · reduce_mod_char
  · constructor <;> reduce_mod_char

theorem real_small_support_projection {P : Type*}
    (L₁ L₂ : (P → ZMod 2) → ZMod 2) (A J : P → ZMod 2)
    (h₁ : L₁ A=1 ∧ L₁ J=1) (h₂ : L₂ A=0 ∧ L₂ J=1)
    (lin₁ : ∀ a b : ZMod 2, L₁ (fun p => a*A p+b*J p)=a*L₁ A+b*L₁ J)
    (lin₂ : ∀ a b : ZMod 2, L₂ (fun p => a*A p+b*J p)=a*L₂ A+b*L₂ J)
    (z₁ : L₁ (fun _ => 0)=0) (z₂ : L₂ (fun _ => 0)=0)
    (a b : ZMod 2) (h : ∀ p, a*A p+b*J p=0) :
    a=0 ∧ b=0 := by
  have he : (fun p => a*A p+b*J p) = (fun _ => 0) := funext h
  have hb : b=0 := by simpa [he,z₂,h₂.1,h₂.2] using (lin₂ a b).symm
  have ha := (lin₁ a b).symm
  rw [he,z₁,h₁.1,h₁.2,hb] at ha
  exact ⟨by simpa using ha, hb⟩

theorem missing_division_forces_power {M d ell j : ℕ}
    (hell : ell.Prime) (hM : M ≠ 0) (hd0 : d ≠ 0)
    (hpow : ell^j ∣ M) (hellM : ell ∣ M)
    (hd : d ∣ M) (hn : ¬d ∣ M/ell) : ell^j ∣ d := by
  have hdM := (Nat.factorization_le_iff_dvd hd0 hM).mpr hd
  have hle := (hell.pow_dvd_iff_le_factorization hM).mp hpow
  apply (hell.pow_dvd_iff_le_factorization hd0).mpr
  by_contra hn'
  have hdiv0 : M/ell ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hellM) hell.pos).ne'
  apply hn
  apply (Nat.factorization_le_iff_dvd hd0 hdiv0).mp
  intro q
  rw [Nat.factorization_div hellM, Finsupp.tsub_apply, hell.factorization]
  by_cases he : q=ell
  · subst q
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne he]
    simpa using hdM q

theorem pocklington_prime_power {p ell j : ℕ}
    (hp : 2 ≤ p) (hell : ell.Prime) (hj : 0 < j)
    (hdiv : ell^j ∣ p-1) (hlarge : p < (ell^j)^2)
    (a : ZMod p) (ha : a^(p-1)=1)
    (hunit : IsUnit (a^((p-1)/ell)-1)) : p.Prime := by
  by_contra hp'
  let m := p.minFac
  have hm : m.Prime := Nat.minFac_prime (by omega)
  have hmD : m ∣ p := Nat.minFac_dvd p
  let f := ZMod.castHom hmD (ZMod m)
  let _ : Fact m.Prime := ⟨hm⟩
  have hfa : (f a)^(p-1)=1 := by simpa only [map_pow,map_one] using congrArg f ha
  have hfin : IsOfFinOrder (f a) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1, by omega, hfa⟩
  have hfa0 : f a ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : p-1 ≠ 0)] at hfa
    exact zero_ne_one hfa
  have hn : ¬orderOf (f a) ∣ (p-1)/ell := by
    intro hd
    have he := orderOf_dvd_iff_pow_eq_one.mp hd
    have hu := hunit.map f
    rw [map_sub,map_pow,map_one,he,sub_self] at hu
    exact not_isUnit_zero hu
  have hellM : ell ∣ p-1 := Nat.dvd_of_pow_dvd hj hdiv
  have hpw := missing_division_forces_power hell (by omega : p-1 ≠ 0)
    hfin.orderOf_pos.ne' hdiv hellM (orderOf_dvd_of_pow_eq_one hfa) hn
  have hcap : ell^j ≤ m-1 := Nat.le_of_dvd (by have := hm.two_le; omega)
    (dvd_trans hpw (ZMod.orderOf_dvd_card_sub_one hfa0))
  have hm2 : m^2 ≤ p := Nat.minFac_sq_le_self (by omega) hp'
  have hle : ell^j ≤ m := by omega
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left hle 2).trans hm2)) hlarge

private theorem cast_powMod {a n p v : ℕ}
    (h : Mathlib.Tactic.Primality.powMod a n p=v) :
    (a : ZMod p)^n=(v : ZMod p) := by
  rw [←Nat.cast_pow, ←ZMod.natCast_mod, ←Mathlib.Tactic.Primality.powMod_def, h]

theorem checked_pocklington {p ell j a : ℕ} (hp : 2 ≤ p)
    (hell : ell.Prime) (hj : 0 < j)
    (hdiv : ell^j ∣ p-1) (hlarge : p < (ell^j)^2)
    (hF : Mathlib.Tactic.Primality.powMod a (p-1) p=1)
    (hR : 0 < Mathlib.Tactic.Primality.powMod a ((p-1)/ell) p)
    (hU : (Mathlib.Tactic.Primality.powMod a ((p-1)/ell) p-1).Coprime p) :
    p.Prime := by
  apply pocklington_prime_power hp hell hj hdiv hlarge (a : ZMod p)
  · simpa using cast_powMod hF
  · have he := cast_powMod (a:=a) (n:=(p-1)/ell) (p:=p) rfl
    have hcast :
        ((Mathlib.Tactic.Primality.powMod a ((p-1)/ell) p-1 : ℕ) : ZMod p) =
          (Mathlib.Tactic.Primality.powMod a ((p-1)/ell) p : ZMod p)-1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hR),Nat.cast_one]
    rw [he, ←hcast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hU

end Yamamura.Research.HierarchicalLargeSupport

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.AdditiveFourRootCut

section Field

variable {F : Type*} [Field F]

theorem pair_eq_of_sum_product (a b c d : F) (hs : a+b=c+d) (hp : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h : (a-c)*(a-d)=0 := by linear_combination a*hs-hp
  rcases mul_eq_zero.mp h with h | h
  · have h₁ := sub_eq_zero.mp h
    exact Or.inl ⟨h₁, by linear_combination hs-h₁⟩
  · have h₁ := sub_eq_zero.mp h
    exact Or.inr ⟨h₁, by linear_combination hs-h₁⟩

theorem odd_torsion_sum_ne_zero (a b : F) (n : ℕ) (hn : Odd n)
    (ha : a^n=1) (hb : b^n=1) (hodd : (-1 : F)≠1) :
    a+b≠0 := by
  intro h
  have e : a=-b := by linear_combination h
  rw [e, Odd.neg_pow hn, hb] at ha
  exact hodd ha

def normalizedProduct (a b : F) : F := a*b/(a+b)^2

def Dfour (u : F) : F := 1-4*u+2*u^2

def Dsix (u : F) : F := 1-6*u+9*u^2-2*u^3

theorem quartic_normalized (a b : F) (hs : a+b≠0) :
    (a^4+b^4)/(a+b)^4 = Dfour (normalizedProduct a b) := by
  unfold Dfour normalizedProduct
  field_simp
  ring

/-- The cubic trace equality reduces the second elementary symmetric
invariant to a polynomial in the first. -/
theorem gap_six_trace_relation (u v : F) (hn : u≠v)
    (h : Dsix u=Dsix v) :
    2*(u*v)=2*(u+v)^2-9*(u+v)+6 := by
  have ht : (u-v)*(2*(u*v)-(2*(u+v)^2-9*(u+v)+6))=0 := by
    unfold Dsix at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hn))

end Field

section Frobenius

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem gap_two_no_proper_pair (a b c d : F) (n : ℕ)
    (hp : p=n+2) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) (hd : d^n=1)
    (hs : a+b=c+d) (h2 : (2:F)≠0) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ap : a^p=a^2 := by rw [hp,pow_add,ha,one_mul]
  have bp : b^p=b^2 := by rw [hp,pow_add,hb,one_mul]
  have cp : c^p=c^2 := by rw [hp,pow_add,hc,one_mul]
  have dp : d^p=d^2 := by rw [hp,pow_add,hd,one_mul]
  have H := congrArg (fun x : F ↦ x^p) hs
  change (a+b)^p=(c+d)^p at H
  rw [add_pow_char,add_pow_char,ap,bp,cp,dp] at H
  have hprod : (2:F)*(a*b-c*d)=0 := by linear_combination (a+b+c+d)*hs-H
  exact pair_eq_of_sum_product a b c d hs
    (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h2))

/-- Normalizing the common sum gives a rational Frobenius map on the
pair product; this version clears the denominator. -/
theorem quartic_frobenius_step (a b : F) (h : a+b≠0)
    (ap : a^p=a^4) (bp : b^p=b^4) :
    (normalizedProduct a b)^p*(Dfour (normalizedProduct a b))^2 =
      (normalizedProduct a b)^4 := by
  rw [← quartic_normalized a b h]
  unfold normalizedProduct
  rw [div_pow, mul_pow, ap, bp]
  have s4 : (a+b)^p=a^4+b^4 := by rw [add_pow_char,ap,bp]
  have hn : a^4+b^4≠0 := by rw [← s4]; exact pow_ne_zero _ h
  have hp2 : ((a+b)^2)^p=(a^4+b^4)^2 := by rw [← pow_mul,Nat.mul_comm 2 p,pow_mul,s4]
  rw [hp2]
  field_simp

/-- A proper gap-four collision between normalized products forces
a numerical characteristic obstruction. -/
theorem quartic_characteristic_cut (u v : F)
    (huv : u≠v) (hu : u≠0) (hv : v≠0) (h2 : (2:F)≠0) (h3 : (3:F)≠0)
    (hD : Dfour u=Dfour v)
    (huF : u^p*(Dfour u)^2=u^4)
    (hvF : v^p*(Dfour v)^2=v^4) :
    (84550:F)=0 := by
  let k := u*v
  let d := Dfour u
  have hsum : u+v=2 := by
    have hfac : (2:F)*(u-v)*(u+v-2)=0 := by
      unfold Dfour at hD
      linear_combination hD
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero h2 (sub_ne_zero.mpr huv)))
  have hd : d=1-2*k := by
    dsimp [d,k,Dfour]
    linear_combination 2*u*hsum
  have hpow : u^p+v^p=2 := by
    rw [← add_pow_char,hsum]
    calc
      (2:F)^p=(1+1:F)^p := by norm_num
      _=2 := by rw [add_pow_char,one_pow]; norm_num
  rw [← hD] at hvF
  have hfour : (2:F)*d^2=16-16*k+2*k^2 := by
    dsimp [d,k]
    linear_combination huF+hvF-(Dfour u)^2*hpow+
      (u+v+2)*((u+v)^2+4-4*u*v)*hsum
  have hk1 : k≠1 := by
    intro hk
    have hsq : (u-v)^2=0 := by
      dsimp [k] at hk
      linear_combination (u+v+2)*hsum-4*hk
    exact pow_ne_zero _ (sub_ne_zero.mpr huv) hsq
  have hk3 : 3*k+7=0 := by
    have hf : (2:F)*(k-1)*(3*k+7)=0 := by
      linear_combination hfour-2*(d+(1-2*k))*hd
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero h2 (sub_ne_zero.mpr hk1))
  have hk7 : 3*k= -7 := by linear_combination hk3
  have hpK : k^p=k := by
    have hh := congrArg (frobenius F p) hk7
    simp only [map_mul, map_ofNat, map_neg] at hh
    change (3:F)*k^p=-7 at hh
    have hmul : (3:F)*(k^p-k)=0 := by linear_combination hh-hk7
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h3)
  have hd4 : k^p*d^4=k^4 := by
    dsimp [k,d]
    calc
      (u*v)^p*(Dfour u)^4 =
          (u^p*(Dfour u)^2)*(v^p*(Dfour u)^2) := by rw [mul_pow]; ring
      _ = (u*v)^4 := by rw [huF,hvF,mul_pow]
  have hkCube : d^4=k^3 := by
    rw [hpK] at hd4
    have hh : k*(d^4-k^3)=0 := by linear_combination hd4
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hu hv))
  have hrs : (3:F)*d=17 := by linear_combination 3*hd-2*hk7
  have e1 : ((3:F)*d)^4=17^4 := congrArg (fun x : F ↦ x^4) hrs
  have e2 : ((3:F)*k)^3=(-7)^3 := congrArg (fun x : F ↦ x^3) hk7
  linear_combination 81*hkCube -e1+3*e2

end Frobenius

end Yamamura.Research.AdditiveFourRootCut

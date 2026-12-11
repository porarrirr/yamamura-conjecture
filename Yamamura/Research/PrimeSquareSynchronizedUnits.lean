module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.PrimeSquareSynchronizedUnits

open scoped BigOperators

theorem period_reduce {M : Type*} [Monoid M] (a : M) {d k : ℕ} (h : a^d=1) :
    a^k = a^(k%d) := by
  calc
    _ = a^(k%d+d*(k/d)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem square_period_transport {M : Type*} [Monoid M] (a : M) {d q u : ℕ}
    (h : a^d=1) (hr : q%d = u%d) : a^(q*q)=a^(u*u) := by
  rw [period_reduce a (k:=q*q) h, period_reduce a (k:=u*u) h,
    Nat.mul_mod q q d, Nat.mul_mod u u d, hr]

theorem geometric_negative_unit {F : Type*} [Field F] (n : ℕ)
    (h₃ : (3 : F) ≠ 0) (h : (-2 : F)^n = 16) :
    (∑ j ∈ Finset.range n, (-2 : F)^j) = -5 := by
  have h₁ : (-2 : F) ≠ 1 := by
    intro he
    apply h₃
    linear_combination -he
  rw [geom_sum_eq h₁, h]
  field_simp; ring

theorem geometric_positive_unit {F : Type*} [Field F] (n : ℕ)
    (h₃ : (3 : F) ≠ 0) (h : (-2 : F)^n = -2) :
    (∑ j ∈ Finset.range n, (-2 : F)^j) = 1 := by
  have h₁ : (-2 : F) ≠ 1 := by
    intro he
    apply h₃
    linear_combination -he
  rw [geom_sum_eq h₁, h]
  exact div_self (sub_ne_zero.mpr h₁)

theorem square_factor {F : Type*} [Field F] (q n : ℕ) (hn : n%2=1) :
    (q:F)^2 * ((2:F)⁻¹)^(n-1) * (-5:F) =
      (-5:F)*((q:F) * ((2:F)⁻¹)^((n-1)/2))^2 := by
  rw [mul_pow, ← pow_mul, show (n-1)/2*2=n-1 by omega]
  ring

theorem square_multiple_nonsquare {F : Type*} [Field F] {a b : F}
    (hb : b≠0) (ha : ∀ z : F, z^2 ≠ a) : ∀ z : F, z^2 ≠ a*b^2 := by
  intro z h
  apply ha (z/b)
  rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]

/-- Pocklington's order argument with a single completely known 2-part. -/
theorem two_power_certificate (q a t : ℕ) (hq : 2≤q) (ho : q%2=1)
    (hF : q<(2^(t+1))^2) (hd : 2^(t+1) ∣ q-1)
    (ha : a^((q-1)/2)%q=q-1) : q.Prime := by
  by_contra qcomp
  let p := q.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have pdq : p ∣ q := Nat.minFac_dvd _
  have psq : p^2 ≤ q := Nat.minFac_sq_le_self (by omega) qcomp
  let _ : Fact p.Prime := ⟨hpp⟩
  have hm1 : (-1 : ZMod p) ≠ 1 := by
    intro hh
    have htwo : (2 : ZMod p) = 0 := by linear_combination -hh
    have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
    have he := le_antisymm (Nat.le_of_dvd (by decide) hpd) hpp.two_le
    rw [he] at pdq
    omega
  obtain ⟨k,hk⟩ := hd
  have hexp : (q-1)/2=2^t*k := by
    rw [hk,pow_succ,mul_right_comm]
    omega
  have hmod : a^((q-1)/2)%p=(q-1)%p := by
    rw [← Nat.mod_mod_of_dvd _ pdq,ha]
  have hcast : ((q-1 : ℕ) : ZMod p)=-1 := by
    rw [Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff q p).mpr pdq, Nat.cast_one]
    simp
  have hx : (a : ZMod p)^((q-1)/2)=-1 := by
    have he := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hmod
    simpa only [Nat.cast_pow,hcast] using he
  let z := (a : ZMod p)^k
  have hz : z^(2^t) = -1 := by
    dsimp [z]
    rw [← pow_mul,mul_comm k,← hexp,hx]
  have ht : z^(2^(t+1))=1 := by rw [pow_succ,pow_mul,hz]; ring
  have hzn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at hz
    exact (neg_ne_zero.mpr one_ne_zero) hz.symm
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord := orderOf_eq_prime_pow (p:=2) (hz ▸ hm1) ht
  have hD : 2^(t+1) ∣ p-1 := by rw [← hord]; exact ZMod.orderOf_dvd_card_sub_one hzn
  have hl : 2^(t+1) ≤ p := (Nat.le_of_dvd (Nat.sub_pos_of_lt hpp.one_lt) hD).trans (Nat.sub_le ..)
  exact (not_le_of_gt hF) ((Nat.pow_le_pow_left hl 2).trans psq)

def powModFuel (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, e => if e=0 then 1%m else
      (powModFuel b m f (e/2)^2*b^(e%2))%m

theorem powModFuel_correct (b m f e : ℕ) (h : e<2^f) :
    powModFuel b m f e = b^e%m := by
  induction f generalizing e with
  | zero =>
    have he : e=0 := by simpa using h
    subst e
    rfl
  | succ f ih =>
    by_cases he : e=0
    · subst e
      simp [powModFuel]
    have hf : e/2<2^f := by
      rw [pow_succ] at h
      omega
    rw [powModFuel,ite_eq_right he,ih _ hf]
    calc
      _ = (((b^(e/2)%m)^2%m)*b^(e%2))%m := (Nat.mod_mul_mod ..).symm
      _ = _ := by
        rw [← Nat.pow_mod,Nat.mod_mul_mod,← pow_mul,← pow_add,
          show e/2*2+e%2=e by omega]

def q920 : ℕ :=
  3646226494202996244026204615470352959554265102615311793308835187962171138377761086566375996673034840177930155277744083249086732085617491969
def f920 : ℕ := 2^231
def q1062 : ℕ :=
  8609408745127093087472786086573595793424612157848805250151199314638548733243328231049331706283134031689268146742407625813961859408698413453981383269461058912257
def f1062 : ℕ := 2^266

def ps920 : List (ℕ × ℕ) :=
  [(583859,26539),(583619,41687),(583339,97223),(583459,97243),(582299,291149),
   (582419,291209),(582499,291249),(582859,291429),(582899,291449),
   (583019,291509),(583139,291569),(584099,292049)]

def ps1062 : List (ℕ × ℕ) :=
  [(1395059,99647),(1392539,696269),(1392779,696389),(1393019,696509),
   (1393619,696809),(1393739,696869),(1393979,696989),(1394579,697289),
   (1394699,697349),(1395179,697589),(1395419,697709),(1395659,697829)]

def row (q e : ℕ) (pd : ℕ × ℕ) : Bool :=
  let p := pd.1
  let d := pd.2
  p%40 == 19 && q%p != 0 && q%d == 2 && q^2/p^e == 2 &&
  powModFuel (p-2) p 32 d == 1 && powModFuel (p-5) p 32 ((p-1)/2) == p-1

set_option exponentiation.threshold 1200 in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 30000 in
theorem anchor920_controls :
    6*2^920 ≤ 4*q920^2 ∧ 4*q920^2 < 7*2^920 ∧ q920%2=1 ∧
    f920^2>q920 ∧ (q920-1)%f920=0 ∧
    powModFuel 3 q920 470 ((q920-1)/2)=q920-1 ∧
    (ps920.map Prod.fst).Nodup ∧
    ps920.all (row q920 48)=true := by decide

set_option exponentiation.threshold 1200 in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 30000 in
theorem anchor1062_controls :
    6*2^1062 ≤ 4*q1062^2 ∧ 4*q1062^2 < 7*2^1062 ∧ q1062%2=1 ∧
    f1062^2>q1062 ∧ (q1062-1)%f1062=0 ∧
    powModFuel 3 q1062 540 ((q1062-1)/2)=q1062-1 ∧
    (ps1062.map Prod.fst).Nodup ∧
    ps1062.all (row q1062 52)=true ∧
    ps1062.all (fun a => a.2%3!=0)=true := by decide

set_option exponentiation.threshold 1200 in
theorem q920_prime : q920.Prime := by
  obtain ⟨_,_,ho,hF,hmd,hpow,_,_⟩ := anchor920_controls
  apply two_power_certificate q920 3 230 (by decide) ho hF
    (Nat.dvd_of_mod_eq_zero hmd)
  rw [← powModFuel_correct 3 q920 470 ((q920-1)/2) (by decide)]
  exact hpow

set_option exponentiation.threshold 1200 in
theorem q1062_prime : q1062.Prime := by
  obtain ⟨_,_,ho,hF,hmd,hpow,_,_,_⟩ := anchor1062_controls
  apply two_power_certificate q1062 3 265 (by decide) ho hF
    (Nat.dvd_of_mod_eq_zero hmd)
  rw [← powModFuel_correct 3 q1062 540 ((q1062-1)/2) (by decide)]
  exact hpow

def q920_second : ℕ :=
  3646226569558948347918876951332689261402277017426538031832967796040750752514943239838426040665321250467139699579225526658119062636778749953

set_option exponentiation.threshold 1200 in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 30000 in
theorem q920_second_prime : q920_second.Prime := by
  have hpow : powModFuel 3 q920_second 470 ((q920_second-1)/2)=q920_second-1 := by decide
  apply two_power_certificate q920_second 3 230 (by decide) (by decide)
    (by decide) (by decide)
  rw [← powModFuel_correct 3 q920_second 470 ((q920_second-1)/2) (by decide)]
  exact hpow

def q920_third : ℕ :=
  3646226600957261724540823757941996053838948648597882297884689716073492258405435803701780225662107254754310343038176128078549200366429274113

set_option exponentiation.threshold 1200 in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 30000 in
theorem q920_third_prime : q920_third.Prime := by
  have hpow : powModFuel 3 q920_third 470 ((q920_third-1)/2)=q920_third-1 := by decide
  apply two_power_certificate q920_third 3 230 (by decide) (by decide)
    (by decide) (by decide)
  rw [← powModFuel_correct 3 q920_third 470 ((q920_third-1)/2) (by decide)]
  exact hpow

def q920_positive : ℕ :=
  3646226474061775432121508899792299707229995402503913754999168112868564634211055352937557555534621680986306829163864323006261122148222369793

set_option exponentiation.threshold 1200 in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 30000 in
theorem q920_positive_prime : q920_positive.Prime := by
  have hpow : powModFuel 5 q920_positive 470 ((q920_positive-1)/2)=q920_positive-1 := by decide
  apply two_power_certificate q920_positive 5 230 (by decide) (by decide)
    (by decide) (by decide)
  rw [← powModFuel_correct 5 q920_positive 470 ((q920_positive-1)/2) (by decide)]
  exact hpow

end Yamamura.Research.PrimeSquareSynchronizedUnits

module

public import Yamamura.Research.Band3Inert
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.CharP.Lemmas

/-! # A third-band certificate using modular powers only -/

public section
namespace Yamamura.Research.OddSquare

private theorem order_prime_exponent {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hodd : r ≠ 2) (hpow : (3 : ZMod r)^q = 1) : q ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have h3 : (3:ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.pos.ne'] at hpow
    exact zero_ne_one hpow
  have hd : orderOf (3:ZMod r) ∣ r-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h3)
  have hone : orderOf (3:ZMod r) ≠ 1 := by
    intro h
    have h1 := pow_orderOf_eq_one (3:ZMod r)
    rw [h,pow_one] at h1
    have h2 : ((2 : ℕ) : ZMod r) = 0 := by
      change (2:ZMod r) = 0
      linear_combination h1
    have h2r := Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    have := hr.one_lt
    omega
  rwa [((Nat.dvd_prime hq).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow)).resolve_left hone] at hd

/-- In this range primality of the candidate need not be assumed:
its least prime factor already exceeds q. -/
theorem third_prime_of_power {q p : ℕ} (hq : q.Prime) (hp : 1 < p)
    (hod : p%2 = 1) (hle : p ≤ q^2) (hpow : (3:ZMod p)^q = 1) :
    p.Prime ∧ q ∣ p-1 := by
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime hp.ne'
  have hrp : r ∣ p := Nat.minFac_dvd _
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrp
    omega
  have hm := congrArg (ZMod.castHom hrp (ZMod r)) hpow
  rw [map_pow, map_ofNat, map_one] at hm
  have h0 := order_prime_exponent hq hr hr2 hm
  have hrlt := Nat.le_of_dvd (show 0 < r-1 by have := hr.one_lt; omega) h0
  have hpr : p.Prime := by
    by_contra hh
    have hrr : r^2 ≤ p := Nat.minFac_sq_le_self (by omega) hh
    have hh' := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp (hrr.trans hle)
    have := hr.one_lt
    omega
  exact ⟨hpr, order_prime_exponent hq hpr (by omega) hpow⟩

/-- Euler's inertness sign produces the actual quadratic conjugate
pair. The roots are the integral scalings of the two Band-3 roots. -/
theorem third_inert_of_power {p : ℕ} (hp : p.Prime) (h13 : 13 < p)
    (hpow : (-39:ZMod p)^(p/2) = -1) : ThirdInert p := by
  let : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  have hodd := hp.odd_of_ne_two (by omega)
  have heq : p = 2*(p/2)+1 := by have := Nat.odd_iff.mp hodd; omega
  have h2 : (2:F) ≠ 0 := by
    change ((2:ℕ):F) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-39:F) (by decide : 0 < 2)
  have hsign : (-39:F)^(p/2) = -1 := by
    have hs := congrArg (algebraMap (ZMod p) F) hpow
    rwa [map_pow, map_neg, map_ofNat, map_neg, map_one] at hs
  have hz0 : z ≠ 0 := by
    intro h
    rw [← hz,h,zero_pow (by decide),zero_pow (by omega)] at hsign
    exact one_ne_zero (neg_eq_zero.mp hsign.symm)
  have hzp : z^p = -z := by
    calc z^p = z^(2*(p/2)+1) := congrArg (z ^ ·) heq
         _ = -z := by rw [pow_succ,pow_mul,hz,hsign,neg_one_mul]
  have h2p : (2:F)^p = 2 := by
    rw [show (2:F)=1+1 by ring, add_pow_char _ _ p, one_pow]
  have h3p : (-3:F)^p = -3 := by
    rw [hodd.neg_pow, show (3:F)=2+1 by ring, add_pow_char _ _ p, h2p, one_pow]
  refine ⟨hp,h13,F,inferInstance,inferInstance,(-3+z)/2,(-3-z)/2,?_,?_,?_,?_,?_⟩
  · field_simp; ring
  · field_simp; linear_combination -hz
  · rw [div_pow, add_pow_char _ _ p, h3p, hzp, h2p, sub_eq_add_neg]
  · rw [div_pow, sub_eq_add_neg, add_pow_char _ _ p, h3p, hodd.neg_pow, hzp, h2p,
      neg_neg]
  · intro h
    have h' := (div_left_inj₀ h2).mp h
    apply hz0
    apply mul_left_cancel₀ h2
    linear_combination h'

private theorem nonsquare_euler {p : ℕ} (hp : p.Prime) (h13 : 13 < p) {x : ZMod p}
    (h : x^(p/2) = -1) : ¬ IsSquare x := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hod := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rintro ⟨u, hu⟩
  rw [hu, ← pow_two, ← pow_mul, show 2*(p/2) = p-1 by omega] at h
  by_cases h0 : u = 0
  · rw [h0,zero_pow (by omega)] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  rw [ZMod.pow_card_sub_one_eq_one h0] at h
  exact h2 (by linear_combination h)

/-- For prime roots, these modular powers on an odd *integer* in the band
suffice. There is no assumption on primality of the auxiliary integer,
the large resultant, local units, or its discriminant. -/
theorem third_prime_square_powers {q p : ℕ} (hq : q.Prime) (hq2 : 2 < q) (h13 : 13 < p)
    (hod : p%2=1) (hl : 3*p ≤ q^2) (hu : q^2 < 4*p)
    (hn : (3:ZMod p)^q = 1) (hi : (-39:ZMod p)^(p/2) = -1)
    (hc : (11*(4*(3:ZMod p)^(q/2+1)+3))^(p/2) = -1) :
    ThirdDetects q p := by
  obtain ⟨hp,hdiv⟩ := third_prime_of_power hq (by omega) hod (by omega) hn
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  refine third_norm_gcd hodd ⟨hl,hu⟩ (third_inert_of_power hp h13 hi) ⟨?_,?_⟩ ?_
  · rw [pow_two q, pow_mul, hn, one_pow]
  · have hshift : q^2/2+1 = q*(q/2)+(q/2+1) := by
      have h : q^2 = 2*(q*(q/2)+(q/2))+1 := by
        have hh : q = 2*(q/2)+1 := by omega
        linear_combination (q+1)*hh
      omega
    rw [hshift, pow_add, pow_mul, hn, one_pow, one_mul]
    exact nonsquare_euler hp h13 hc
  · have hcop : q.Coprime (p+1) := by
      apply hq.coprime_iff_not_dvd.mpr
      intro hq'
      have h2 := Nat.dvd_sub hq' hdiv
      rw [show p+1-(p-1) = 2 by omega] at h2
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    rw [(hcop.pow_left _).gcd_eq_one, pow_one]
    omega

private theorem q_prime_58118941 : Nat.Prime 58118941 := by
  refine lucas_primality _ 6 ?_ ?_
  · change (6:ZMod 58118941)^58118940 = 1
    reduce_mod_char
  intro r hr hd
  rw [show 58118941-1 = 2*2*3*3*5*11*149*197 by decide] at hd
  simp only [hr.dvd_mul] at hd
  have h2 := Nat.prime_two
  have h3 := Nat.prime_three
  have h5 : Nat.Prime 5 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h149 : Nat.Prime 149 := by norm_num
  have h197 : Nat.Prime 197 := by norm_num
  simp only [Nat.dvd_prime h2, Nat.dvd_prime h3, Nat.dvd_prime h5, Nat.dvd_prime h11,
    Nat.dvd_prime h149, Nat.dvd_prime h197, hr.ne_one, false_or] at hd
  rcases hd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

/-- An exponent-one witness well beyond the main finite prefix. This is a
control, not a claim that this prime root is in the residual set. -/
theorem third_58118941 : ThirdDetects 58118941 856049341627307 := by
  apply third_prime_square_powers q_prime_58118941 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  · reduce_mod_char
  · change (-39 : ZMod 856049341627307)^428024670813653 = -1
    reduce_mod_char
  · change (11*(4*(3:ZMod 856049341627307)^29059471+3))^428024670813653 = -1
    reduce_mod_char

/-- The orientation example reaches the actual discriminant and Galois
group. The explicit p=149 second-band control prevents interpreting this
as an instance of the residual hypothesis. -/
theorem third_58118941_check :
    ThirdQuarter 58118941 ∧ Detects 58118941 149 ∧
    ¬ IsSquare (truncatedLog (58118941^2)).discr ∧
    Nonempty ((truncatedLog (58118941^2)).Gal ≃* Equiv.Perm (Fin (58118941^2))) := by
  refine ⟨?_, ?_, third_58118941.nonsquare (by decide),
    third_58118941.symmetric (by decide) (by decide)⟩
  · unfold ThirdQuarter
    decide +kernel
  · have hp : Nat.Prime 149 := by norm_num
    refine ⟨hp,by decide,⟨7,by decide,by decide,by decide⟩,nonsquare_euler hp (by decide) ?_⟩
    change (3*(2^3377811302961481+1):ZMod 149)^74 = -1
    reduce_mod_char

end Yamamura.Research.OddSquare

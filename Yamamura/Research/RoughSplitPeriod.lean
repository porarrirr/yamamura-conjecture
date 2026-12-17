module

public import Yamamura.Research.OddSquareCriterion
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum.Prime

/-! # Second-band tests with an odd part of the period

Keep the odd period v and the short power of two separately. In particular
the shifts 3 and -3 have different dyadic requirements even though the
nontrivial quadratic tests in both cases reduce to 3 and 7.
-/

@[expose] public section
namespace Yamamura.Research.OddSquare.RoughSplitPeriod

def Band (m p : ℕ) : Prop :=
  ∃ e : ℕ, 0 < e ∧ 2 * p^e ≤ m^2 ∧ m^2 < 3 * p^e

private theorem mod_four {m : ℕ} (ho : m % 2 = 1) : m^2 % 4 = 1 := by
  have h := Nat.eight_dvd_sq_sub_one_of_odd (Nat.odd_iff.mpr ho)
  have hm : 1 ≤ m := by omega
  have := Nat.pow_le_pow_left hm 2
  omega

private theorem prime_signs {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1)
    (h3 : p % 3 = 2) (h7 : p % 7 = 2 ∨ p % 7 = 4) :
    ¬ IsSquare (3 : ZMod p) ∧ IsSquare (7 : ZMod p) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 3) h4 (by decide)
    rw [← ZMod.natCast_mod p 3, h3] at hr
    norm_num at hr
    intro h
    obtain ⟨x,hx⟩ := hr.mp h
    have hx' : ∀ y : ZMod 3, 2 ≠ y * y := by decide
    exact hx' x hx
  · have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 7) h4 (by decide)
    rw [← ZMod.natCast_mod p 7] at hr
    norm_cast at hr
    suffices IsSquare ((p % 7 : ℕ) : ZMod 7) by simpa using hr.mpr this
    rcases h7 with h|h
    · rw [h]
      exact ⟨3, by decide⟩
    · rw [h]
      exact ⟨2, by decide⟩

private theorem two_ne {p : ℕ} (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

private theorem cancel {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hb : b ≠ 0) (ha : ¬ IsSquare a) (hs : IsSquare b) : ¬ IsSquare (a*b) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,hy⟩ := hs
  have hy0 : y ≠ 0 := fun hy0 => hb (by rw [hy, hy0, zero_mul])
  apply ha
  refine ⟨x/y, ?_⟩
  rw [div_mul_div_comm, ← hy, eq_div_iff hb, hx]

/-- At p = 4v + 1 with v odd, matching the exponent 3 modulo v
forces the value -8. The exponent is 1 modulo 4. -/
theorem plus_three {m p v : ℕ} (hp : p.Prime) (hv : v % 2 = 1) (he : p = 4*v+1)
    (h3 : p % 3 = 2) (h7 : p % 7 = 2 ∨ p % 7 = 4)
    (ho : m % 2 = 1) (hb : Band m p) (hm : m^2 ≡ 3 [MOD v]) : Detects m p := by
  let : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ p := by omega
  have h2 := two_ne h5
  have h4 : p % 4 = 1 := by omega
  have hc : Nat.Coprime 4 v := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hv)).pow_left 2
  have ht : m^2 ≡ 3 + 2*v [MOD 4*v] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    constructor
    · have := mod_four ho
      unfold Nat.ModEq
      omega
    · exact hm.trans (by simp [Nat.ModEq, Nat.add_mod])
  have hz : (2 : ZMod p)^(2*v) = -1 := by
    rw [show 2*v = p/2 by omega]
    refine (ZMod.pow_div_two_eq_neg_one_or_one p h2).resolve_left ?_
    intro hh
    have := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mp
      ((ZMod.euler_criterion p h2).mpr hh)
    omega
  have hpow := pow_eq_pow_of_modEq ht
    (show (2 : ZMod p)^(4*v) = 1 by
      rw [show 4*v = p-1 by omega, ZMod.pow_card_sub_one_eq_one h2])
  obtain ⟨hn,hs⟩ := prime_signs h4 h3 h7
  have h7ne : (7 : ZMod p) ≠ 0 := by
    change ((7 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  refine ⟨hp,h5,hb,?_⟩
  rw [hpow, pow_add, hz, show (2:ZMod p)^3 * (-1) + 1 = -1 * 7 by ring]
  exact cancel (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) h7ne) hn
    (((ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)).mul hs)

/-- At p = 16v + 1, v | m²+3 gives 2^(m²+3) = ±1. Both signs
give a nonsquare when 3 is a nonsquare and 7 is a square. -/
theorem minus_three {m p v : ℕ} (hp : p.Prime) (hv : v % 2 = 1) (he : p = 16*v+1)
    (h3 : p % 3 = 2) (h7 : p % 7 = 2 ∨ p % 7 = 4)
    (ho : m % 2 = 1) (hb : Band m p) (hm : v ∣ m^2 + 3) : Detects m p := by
  let : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ p := by omega
  have h2 := two_ne h5
  have hc : Nat.Coprime 4 v := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hv)).pow_left 2
  have h4 := mod_four ho
  obtain ⟨j,hj⟩ := hc.mul_dvd_of_dvd_of_dvd (show 4 ∣ m^2+3 by omega) hm
  have hs2 := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (.inl (by omega))
  have ht : ((2 : ZMod p)^(m^2+3))^2 = 1 := by
    rw [← pow_mul, hj, show 4*v*j*2 = p/2*j by rw [show p/2 = 8*v by omega]; ring,
      pow_mul, (ZMod.euler_criterion p h2).mp hs2, one_pow]
  obtain ⟨hn,hs⟩ := prime_signs (by omega) h3 h7
  have h7ne : (7 : ZMod p) ≠ 0 := by
    change ((7 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  refine ⟨hp,h5,hb,?_⟩
  intro h
  have h' := h.mul (hs2.mul (IsSquare.mul_self (2 : ZMod p)))
  rw [show (3 : ZMod p) * (2^(m^2)+1) * (2*(2*2)) = 3 * (2^(m^2+3)+8) by
    rw [pow_add]; ring] at h'
  rcases sq_eq_one_iff.mp ht with ha|ha
  · rw [ha, show (1:ZMod p)+8 = 3*3 by ring] at h'
    exact cancel (mul_ne_zero h3ne h3ne) hn (IsSquare.mul_self 3) h'
  · rw [ha, show (-1:ZMod p)+8 = 7 by ring] at h'
    exact cancel h7ne hn hs h'

/-- The odd divisors of m²+3 are 1 modulo 3 when 3 does not divide m.
The proof uses a primitive cube root of unity at each prime divisor. -/
theorem split_divisor {m v : ℕ} (h3 : ¬ 3 ∣ m) (hv : v % 2 = 1)
    (hd : v ∣ m^2+3) : v % 3 = 1 := by
  induction v using induction_on_primes with
  | zero => omega
  | one => decide
  | prime_mul q a hq ih =>
    have ho := Nat.odd_mul.mp (Nat.odd_iff.mpr hv)
    have ha := ih (Nat.odd_iff.mp ho.2) (dvd_of_mul_left_dvd hd)
    have hdiv : q ∣ m^2+3 := dvd_of_mul_right_dvd hd
    have hq3 : q ≠ 3 := by
      intro heq
      subst q
      exact h3 (Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ m^2 by omega))
    have hq5 : 5 ≤ q := by
      have := Nat.odd_iff.mp ho.1
      have := hq.two_le
      omega
    let : Fact q.Prime := ⟨hq⟩
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let x : ZMod q := (m-1)/2
    have h2 := two_ne hq5
    have hh : (m:ZMod q)^2 + 3 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (m^2+3) q).mpr hdiv
    have hx : x^2+x+1 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero h2 h2)
      rw [mul_zero]
      calc
        _ = (2*x)^2 + 2*(2*x) + 4 := by ring
        _ = _ := by
          rw [show 2*x = (m:ZMod q)-1 from mul_div_cancel₀ _ h2, ← hh]
          ring
    have hne : x ≠ 1 := by
      intro hx1
      have hz : (3:ZMod q) = 0 := by rw [hx1] at hx; norm_num at hx; exact hx
      have hq' : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < q) hq'
    have h0 : x ≠ 0 := by intro e; simp [e] at hx
    have hpow : x^3 = 1 := by
      rw [show x^3 = (x-1)*(x^2+x+1)+1 by ring, hx, mul_zero, zero_add]
    have horder := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
    rw [orderOf_eq_prime hpow hne] at horder
    rw [Nat.mul_mod, ha, show q % 3 = 1 by omega]

/-- A precise limitation of the inverse test. When 3 does not divide
m, the first three possible 2-parts of p-1 cannot give a detector
whose odd part divides m²+3, even if prime powers are allowed. -/
theorem no_smaller_two_part {m p v : ℕ} (ho : m % 2 = 1) (h3 : ¬ 3 ∣ m)
    (hv : v % 2 = 1) (hd : v ∣ m^2+3)
    (he : p = 2*v+1 ∨ p = 4*v+1 ∨ p = 8*v+1) : ¬ Detects m p := by
  rintro ⟨hp,h5,_,hns⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hv3 := split_divisor h3 hv hd
  have hp3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have he4 : p = 4*v+1 := by omega
  have h4 := mod_four ho
  have hc : Nat.Coprime 4 v := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hv)).pow_left 2
  obtain ⟨j,hj⟩ := hc.mul_dvd_of_dvd_of_dvd (show 4 ∣ m^2+3 by omega) hd
  have h2 := two_ne h5
  have hpow : (2:ZMod p)^(m^2+3) = 1 := by
    rw [hj, show 4*v = p-1 by omega, pow_mul, ZMod.pow_card_sub_one_eq_one h2, one_pow]
  have hn2 : ¬ IsSquare (2:ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (p := p) (by omega)]
    omega
  have hn3 : ¬ IsSquare (3:ZMod p) := by
    have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3)
      (by omega) (by decide)
    rw [← ZMod.natCast_mod p 3, show p % 3 = 2 by omega] at hr
    norm_num at hr
    intro h
    obtain ⟨x,hx⟩ := hr.mp h
    exact (by decide : ∀ y : ZMod 3, 2 ≠ y*y) x hx
  have h3ne : (3:ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hs : IsSquare ((3:ZMod p)*2) := by
    apply (ZMod.euler_criterion p (mul_ne_zero h3ne h2)).mpr
    rw [mul_pow,
      (ZMod.pow_div_two_eq_neg_one_or_one p h3ne).resolve_left
        (mt (ZMod.euler_criterion p h3ne).mpr hn3),
      (ZMod.pow_div_two_eq_neg_one_or_one p h2).resolve_left
        (mt (ZMod.euler_criterion p h2).mpr hn2)]
    simp
  apply hns
  have h16 : (2:ZMod p)^4 ≠ 0 := pow_ne_zero _ h2
  have ht := (hs.mul (IsSquare.sq 3)).div (IsSquare.sq ((2:ZMod p)^2))
  rw [← pow_mul, show 2*2 = (4:ℕ) by decide] at ht
  convert ht using 1
  rw [eq_div_iff h16]
  calc
    _ = 6*((2:ZMod p)^(m^2+3)+8) := by rw [pow_add]; ring
    _ = _ := by rw [hpow]; ring

/-- The initial roots are above the certified prefix, and their
second-band tests use two distinct odd prime factors each. -/
theorem examples (j : ℕ) :
    (¬ IsSquare (truncatedLog ((87768731*7877^j)^2)).discr ∧
      Nonempty ((truncatedLog ((87768731*7877^j)^2)).Gal ≃*
        Equiv.Perm (Fin ((87768731*7877^j)^2)))) ∧
    (¬ IsSquare (truncatedLog ((58816621*6449^j)^2)).discr ∧
      Nonempty ((truncatedLog ((58816621*6449^j)^2)).Gal ≃*
        Equiv.Perm (Fin ((58816621*6449^j)^2)))) := by
  have h : Detects 87768731 7877 :=
    plus_three (v := 1969) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) ⟨4, by decide⟩ (by decide)
  have h' : Detects 58816621 6449 :=
    minus_three (v := 403) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) ⟨4, by decide⟩ (by decide)
  exact ⟨h.tower (by decide) j, h'.tower (by decide) j⟩

end Yamamura.Research.OddSquare.RoughSplitPeriod

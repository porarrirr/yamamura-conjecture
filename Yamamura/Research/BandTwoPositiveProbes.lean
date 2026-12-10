import Yamamura.Research.OddCyclotomicPositivity

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Yamamura.Research.BandTwoPositiveProbes

open Polynomial BandTwoAngular ActualAngularSelector TruncatedLogConductorProduct

private theorem minus_two_ne_one {p : ℕ} (hp : 5 ≤ p) : (-2 : ZMod p) ≠ 1 := by
  have h : (3 : ZMod p) ≠ 0 := by
    rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) from rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun H ↦ (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) H)
  intro H
  apply h
  linear_combination -H

/-- A signed band-two witness at any odd prime; conjugate-pair positivity
replaces the previous requirement that −1 be a square. -/
theorem actual_witness_of_geom {p e s : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hs : Odd s) (he : 1 ≤ e) (hlo : 2 * p ^ e ≤ s*s) (hhi : s*s < 3 * p ^ e)
    (hgeom : ¬ IsSquare ((geom (ZMod p) (ordCompl[p] s * ordCompl[p] s)).eval (-2))) :
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  let n := s*s
  let t := ordCompl[p] s
  let N := t*t
  have hp : p.Prime := Fact.out
  have hs0 : s ≠ 0 := by
    obtain ⟨k,hk⟩ := hs
    omega
  have ht0 : 0 < t := Nat.ordCompl_pos p hs0
  have hN : 0 < N := Nat.mul_pos ht0 ht0
  have hNt : ordCompl[p] n = N := Nat.ordCompl_mul _ _ _
  have htOdd : Odd t := by
    obtain ⟨k, hk⟩ := show t ∣ s from Nat.ordCompl_dvd s p
    rw [hk, Nat.odd_mul] at hs
    exact hs.1
  have hEven : Even (N - 1) := by
    obtain ⟨k,hk⟩ := htOdd.mul htOdd
    change N = 2*k + 1 at hk
    exact ⟨k, by omega⟩
  have hn : 2 ≤ n := by
    have he' : 0 < p ^ e := pow_pos hp.pos _
    change 2 * p ^ e ≤ n at hlo
    omega
  obtain ⟨c,hc,hr⟩ := signedProjection_band_two hp (by omega) he hlo hhi hN hEven hNt
  have H : ¬ IsSquare (signedProjection n p : ZMod p) := by
    rw [hr]
    intro h
    have hcs : IsSquare (c ^ (N - 1)) := by
      obtain ⟨k,hk⟩ := hEven
      exact ⟨c ^ k, by rw [hk, pow_add]⟩
    apply hgeom
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ hc)] using h.div hcs
  obtain ⟨r,hr',hrp,ho,_,hd⟩ :=
    discriminant_not_square_of_actual_projected_residue (b := 1) hn rfl hs hp
      (by rw [pow_one]
          exact OddCyclotomicPositivity.actual_projected_nonsquare_of_signed (hs.mul hs) hp H)
  exact ⟨r,hr',hrp,ho,hd⟩

/-- Mersenne-order specialization of the band-two input. The identity
2^D = 1 at the probe evaluates the pure geometric sum at −2 as 2/3.
Credit #302 for the originally proposed Mersenne selection. -/
theorem mersenne_order_witness {p e s D : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hs : Odd s) (hDs : D ∣ s) (hpD : ¬p ∣ D) (hpow : (2 : ZMod p)^D = 1)
    (hchar : ¬ IsSquare ((2 : ZMod p) / 3)) (he : 1 ≤ e)
    (hlo : 2 * p ^ e ≤ s*s) (hhi : s*s < 3 * p ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  apply actual_witness_of_geom hp5 hs he hlo hhi
  let t := ordCompl[p] s
  have htOdd : Odd t := by
    obtain ⟨k,hk⟩ := show t ∣ s from Nat.ordCompl_dvd s p
    rw [hk,Nat.odd_mul] at hs
    exact hs.1
  have htD : D ∣ t := Nat.dvd_ordCompl_of_dvd_not_dvd hDs hpD
  have hDP : D ∣ t*t := dvd_mul_of_dvd_left htD _
  have h2 : (2 : ZMod p)^(t*t) = 1 := by
    obtain ⟨u,hu⟩ := hDP
    rw [hu,pow_mul,hpow,one_pow]
  have hm : (-2 : ZMod p)^(t*t) = -1 := by
    rw [(htOdd.mul htOdd).neg_pow,h2]
  change ¬ IsSquare ((geom (ZMod p) (t*t)).eval (-2))
  rw [geom, eval_geom_sum, geom_sum_eq (minus_two_ne_one hp5), hm,
    show (-1 - 1 : ZMod p) = -2 by ring,
    show (-2 - 1 : ZMod p) = -3 by ring, neg_div_neg_eq]
  exact hchar

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 127) := ⟨by decide⟩

theorem row_7 {s e : ℕ} (hs : Odd s) (hD : 3 ∣ s) (he : 1 ≤ e)
    (hlo : 2 * 7 ^ e ≤ s*s) (hhi : s*s < 3 * 7 ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 7 ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  have hval : ((2 : ZMod 7) / 3) = 3 :=
    (div_eq_iff (by decide : (3 : ZMod 7) ≠ 0)).mpr (by decide)
  apply mersenne_order_witness (D:=3) (by decide) hs hD (by decide) (by decide) _ he hlo hhi
  rw [hval]
  decide

theorem row_31 {s e : ℕ} (hs : Odd s) (hD : 5 ∣ s) (he : 1 ≤ e)
    (hlo : 2 * 31 ^ e ≤ s*s) (hhi : s*s < 3 * 31 ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 31 ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  have hval : ((2 : ZMod 31) / 3) = 11 :=
    (div_eq_iff (by decide : (3 : ZMod 31) ≠ 0)).mpr (by decide)
  apply mersenne_order_witness (D:=5) (by decide) hs hD (by decide) (by decide) _ he hlo hhi
  rw [hval]
  decide

theorem row_127 {s e : ℕ} (hs : Odd s) (hD : 7 ∣ s) (he : 1 ≤ e)
    (hlo : 2 * 127 ^ e ≤ s*s) (hhi : s*s < 3 * 127 ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 127 ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  have hval : ((2 : ZMod 127) / 3) = 43 :=
    (div_eq_iff (by decide : (3 : ZMod 127) ≠ 0)).mpr (by decide)
  apply mersenne_order_witness (D:=7) (by decide) hs hD (by decide) (by decide) _ he hlo hhi
  rw [hval]
  decide

private local instance : Fact (Nat.Prime 79) := ⟨by decide⟩

/-- Exact order-39 detector, from the primitive part of Φ_39(2). -/
theorem row_79 {s e : ℕ} (hs : Odd s) (hD : 39 ∣ s) (he : 1 ≤ e)
    (hlo : 2 * 79 ^ e ≤ s*s) (hhi : s*s < 3 * 79 ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 79 ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  have hval : ((2 : ZMod 79) / 3) = 27 :=
    (div_eq_iff (by decide : (3 : ZMod 79) ≠ 0)).mpr (by decide)
  apply mersenne_order_witness (D:=39) (by decide) hs hD (by decide) (by decide) _ he hlo hhi
  rw [hval]
  decide

private local instance : Fact (Nat.Prime 103) := ⟨by decide⟩

/-- Exact order-51 detector, from the primitive part of Φ_51(2). -/
theorem row_103 {s e : ℕ} (hs : Odd s) (hD : 51 ∣ s) (he : 1 ≤ e)
    (hlo : 2 * 103 ^ e ≤ s*s) (hhi : s*s < 3 * 103 ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 103 ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  have hval : ((2 : ZMod 103) / 3) = 35 :=
    (div_eq_iff (by decide : (3 : ZMod 103) ≠ 0)).mpr (by decide)
  apply mersenne_order_witness (D:=51) (by decide) hs hD (by decide) (by decide) _ he hlo hhi
  rw [hval]
  decide

private local instance : Fact (Nat.Prime 151) := ⟨by decide⟩

/-- Exact order-15 detector, from the primitive part of Φ_15(2). -/
theorem row_151 {s e : ℕ} (hs : Odd s) (hD : 15 ∣ s) (he : 1 ≤ e)
    (hlo : 2 * 151 ^ e ≤ s*s) (hhi : s*s < 3 * 151 ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 151 ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  have hval : ((2 : ZMod 151) / 3) = 51 :=
    (div_eq_iff (by decide : (3 : ZMod 151) ≠ 0)).mpr (by decide)
  apply mersenne_order_witness (D:=15) (by decide) hs hD (by decide) (by decide) _ he hlo hhi
  rw [hval]
  decide

theorem ramified_seven_anchor :
    ∃ r : ℕ, r.Prime ∧ r ≠ 7 ∧
      Odd ((conductorProduct 1750329).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog 1750329).discr := by
  exact row_7 (s:=1323) (e:=7) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem ramified_thirty_one_anchor :
    let n := 7595*7595
    6 * 2 ^ 25 < 4*n ∧ 4*n < 7 * 2 ^ 25 ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_,_,_,_,h⟩ := row_31 (s:=7595) (e:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by decide, by decide, h⟩

private theorem order_of_fin_check {p D : ℕ} (hD : 0 < D) (hPow : (2 : ZMod p)^D = 1)
    (hCheck : ∀ i : Fin D, 0 < i.val → (2 : ZMod p)^i.val ≠ 1) :
    orderOf (2 : ZMod p) = D := by
  have hPos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨D,hD,hPow⟩).orderOf_pos
  have hLe := Nat.le_of_dvd hD (orderOf_dvd_of_pow_eq_one hPow)
  by_contra hNe
  exact hCheck ⟨orderOf (2 : ZMod p), lt_of_le_of_ne hLe hNe⟩ hPos
    (pow_orderOf_eq_one (2 : ZMod p))

theorem order_7 : orderOf (2 : ZMod 7) = 3 :=
  order_of_fin_check (by decide) (by decide) (by decide)

theorem order_31 : orderOf (2 : ZMod 31) = 5 :=
  order_of_fin_check (by decide) (by decide) (by decide)

theorem order_127 : orderOf (2 : ZMod 127) = 7 :=
  order_of_fin_check (by decide) (by decide) (by decide)

theorem order_79 : orderOf (2 : ZMod 79) = 39 :=
  order_of_fin_check (by decide) (by decide) (by decide)

theorem order_103 : orderOf (2 : ZMod 103) = 51 :=
  order_of_fin_check (by decide) (by decide) (by decide)

theorem order_151 : orderOf (2 : ZMod 151) = 15 :=
  order_of_fin_check (by decide) (by decide) (by decide)

theorem strict_q3_79_anchor :
    let n := 117*117
    6 * 2 ^ 13 < 4*n ∧ 4*n < 7 * 2 ^ 13 ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_,_,_,_,h⟩ := row_79 (s:=117) (e:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by decide, by decide, h⟩

theorem strict_q3_103_anchor :
    let n := 15683673*15683673
    6 * 2 ^ 47 < 4*n ∧ 4*n < 7 * 2 ^ 47 ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_,_,_,_,h⟩ := row_103 (s:=15683673) (e:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by decide, by decide, h⟩

theorem strict_q3_151_anchor :
    let n := 225*225
    6 * 2 ^ 15 < 4*n ∧ 4*n < 7 * 2 ^ 15 ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_,_,_,_,h⟩ := row_151 (s:=225) (e:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨by decide, by decide, h⟩

private local instance : Fact (Nat.Prime 89) := ⟨by decide⟩

/-- The square of the Mersenne exponent 1279 has a small band-two witness
outside the exact-order specialization. -/
theorem strict_q3_1279_square :
    let n := 1279*1279
    6 * 2 ^ 20 < 4*n ∧ 4*n < 7 * 2 ^ 20 ∧
      ∃ r : ℕ, r.Prime ∧ r ≠ 89 ∧ Odd ((conductorProduct n).natAbs.factorization r) ∧
        ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  refine ⟨by decide, by decide, ?_⟩
  apply actual_witness_of_geom (p:=89) (e:=3) (s:=1279)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show ordCompl[89] 1279 = 1279 from
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ (by decide)).mpr (Or.inr (by decide))]
  have hp : (-2 : ZMod 89) ^ 88 = 1 := by decide
  have heq : (-2 : ZMod 89) ^ (1279*1279) = (-2 : ZMod 89) ^ 9 := by
    rw [show 1279*1279 = 9 + 88*18589 by decide, pow_add, pow_mul, hp, one_pow, mul_one]
  rw [geom, eval_geom_sum, geom_sum_eq (by decide : (-2 : ZMod 89) ≠ 1), heq]
  have hv : (((-2 : ZMod 89)^9-1)/(-2-1)) = 82 :=
    (div_eq_iff (by decide : (-2 - 1 : ZMod 89) ≠ 0)).mpr (by decide)
  rw [hv]
  decide

end Yamamura.Research.BandTwoPositiveProbes


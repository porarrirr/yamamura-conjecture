module

public import Yamamura.Research.OddSquareCriterion
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A prescribed discriminant squareclass forces the second-band residue
to be its representative times a square, even at primes dividing the root. -/

@[expose] public section
namespace Yamamura.Research.BandTwoSquareclass

open Polynomial DyadicDiscriminantMod8

private theorem integral {d D : ℤ} (hd : Squarefree d)
    (h : IsSquare ((d : ℚ) * D)) : ∃ z : ℤ, D = d * z ^ 2 := by
  obtain ⟨a, ha⟩ := Rat.isSquare_intCast_iff.mp
    (show IsSquare ((d * D : ℤ) : ℚ) by simpa using h)
  have hda : d ∣ a := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [pow_two, ← ha]; exact dvd_mul_right _ _)
  obtain ⟨z, rfl⟩ := hda
  exact ⟨z, mul_left_cancel₀ hd.ne_zero (by rw [ha]; ring)⟩

private theorem transfer {m t : ℕ} {d : ℤ}
    (ht : t^2 = 2*m+1) (hm : Even m) (hs : Squarefree d)
    (hclass : IsSquare ((d : ℚ) * (truncatedLog (2*m+1)).discr)) :
    ∃ z : ℤ, (bandGeom ℤ m).resultant
      (bandIntegral (2*m+1) (bandLCM (2*m+1))) (2*m) (2*m+1) = d * z ^ 2 := by
  have hd := natDegree_truncatedLog (show 0 < 2*m+1 by omega)
  have hl := leadingCoeff_truncatedLog (show 0 < 2*m+1 by omega)
  have hder : (truncatedLog (2*m+1)).derivative = bandGeom ℚ m := by
    rw [derivative_truncatedLog]
    simp [Q, bandGeom, Polynomial.map_sum]
  let n := 2*m+1
  let A := truncatedLog n
  let L := bandLCM n
  let D := (bandGeom ℤ m).resultant (bandIntegral n L) (2*m) n
  have hp : 0 < A.degree := natDegree_pos_iff_degree_pos.mp (by simp [A,n,hd])
  have hf : n*(n-1)/2 = m*n := by
    change (2*m+1)*(2*m+1-1)/2 = m*(2*m+1)
    have hh : (2*m+1)*(2*m+1-1) = m*(2*m+1)*2 := by rw [Nat.add_sub_cancel]; ring
    omega
  have hsign : (-1 : ℚ)^(n*(n-1)/2) = 1 := by
    rw [hf, pow_mul, hm.neg_one_pow, one_pow]
  have hprod : (bandGeom ℚ m).resultant A (2*m) n = (1/(n : ℚ)) * A.discr := by
    have hv := resultant_deriv hp
    change A.natDegree = n at hd
    change A.leadingCoeff = 1/(n : ℚ) at hl
    change A.derivative = bandGeom ℚ m at hder
    rw [hd, hl, hder, hsign, one_mul, show n-1 = 2*m by simp [n]] at hv
    rw [resultant_comm (bandGeom ℚ m) A (2*m) n, pow_mul]
    norm_num
    simpa using hv
  have hscaled : (D : ℚ) = (L : ℚ)^(2*m) * ((1/(n : ℚ)) * A.discr) := by
    change Int.castRingHom ℚ D = _
    unfold D
    rw [← resultant_map_map, bandIntegral_map_rat (dvd_bandLCM n),
      resultant_C_mul_right]
    have hh : (bandGeom ℤ m).map (Int.castRingHom ℚ) = bandGeom ℚ m := by
      simp [bandGeom, Polynomial.map_sum]
    rw [hh, hprod]
  apply integral hs
  obtain ⟨a,ha⟩ := hclass
  change (d : ℚ) * A.discr = a*a at ha
  change IsSquare ((d : ℚ) * D)
  refine ⟨(L : ℚ)^m*a/(t : ℚ), ?_⟩
  have hnt : (n : ℚ) = (t : ℚ)^2 := by exact_mod_cast ht.symm
  rw [hscaled, hnt, mul_comm 2 m, pow_mul]
  have ht0 : (t : ℚ) ≠ 0 := by
    have ht1 : t ≠ 0 := by intro he; simp [he] at ht
    exact_mod_cast ht1
  field_simp
  linear_combination ((L : ℚ) ^ m) ^ 2 * ha

/-- In the second band, even if p divides m or d, the tested residue
must equal d times a square. In particular it vanishes if p divides d. -/
theorem residue {m p e : ℕ} {d : ℤ}
    (ho : m % 2 = 1) (hs : Squarefree d)
    (hclass : IsSquare ((d : ℚ) * (truncatedLog (m^2)).discr))
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 0 < e) (hlo : 2*p^e ≤ m^2) (hhi : m^2 < 3*p^e) :
    ∃ x : ZMod p, 3 * (2^(m^2) + 1) = (d : ZMod p) * x^2 := by
  let : Fact p.Prime := ⟨hp⟩
  let t := m/2
  let j := 2*(t*(t+1))
  have ht : m = 2*t+1 := by unfold t; omega
  have hj : m^2 = 2*j+1 := by unfold j; rw [ht]; ring
  rw [hj] at hclass hlo hhi ⊢
  obtain ⟨z,hz⟩ := transfer hj (even_two_mul _) hs hclass
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let L := bandLCM (2*j+1)
  have hD := dvd_bandLCM (2*j+1)
  have hmax : ¬ p^(e+1) ∣ L := by
    apply prime_pow_not_dvd_bandLCM hp (by omega)
    rw [pow_succ]
    exact hhi.trans_le (by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega))
  have hq : 0 < p^e := Nat.pow_pos hp.pos
  let c : ZMod p := ((L/(2*p^e) : ℕ) : ZMod p)
  have hc : c ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hx := (prime_dvd_quotient_iff_not_pow_dvd hp
      (hD _ hq (by omega)) hmax (hD _ (by omega) hlo)).mp hd
    exact hx ⟨2, by omega⟩
  have hm := secondBandIntegral_resultant_mod he hlo hhi hD hmax h3
  rw [hz, Int.cast_mul, Int.cast_pow] at hm
  change (d : ZMod p) * (z : ZMod p)^2 = c^(2*j) * ((2^(2*j+1)+1)/3) at hm
  refine ⟨3 * (z : ZMod p) / c^j, ?_⟩
  field_simp at hm ⊢
  linear_combination -hm

end Yamamura.Research.BandTwoSquareclass

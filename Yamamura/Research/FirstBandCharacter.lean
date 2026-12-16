module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.SecondBandCoefficients
public import Yamamura.Research.BandResultants
public import Yamamura.Research.EffectiveGrhNonsquare
public import Yamamura.Research.OddSquareGalois
public import Mathlib.Data.Nat.Squarefree
import all Yamamura.Research.BandResultants
import all Yamamura.Research.EffectiveGrhNonsquare

/-! A square discriminant forces the whole first band of odd prime powers
to split in the quadratic field of the squarefree part of the degree.
This includes prime bases dividing the square cofactor. -/

@[expose] public section
namespace Yamamura.Research.FirstBandCharacter

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct
open scoped ArithmeticFunction.vonMangoldt

/-- The coefficient surviving mod `p` is a unit even if `p` divides the degree. -/
private theorem first_digit {p e n : ℕ} (hp : p.Prime) (he : 0 < e)
    (hl : p^e ≤ n) (hu : n < 2*p^e) :
    ((denominator n / p^e : ℕ) : ZMod p) ≠ 0 ∧
    (integralPoly n (denominator n)).map (Int.castRingHom (ZMod p)) =
      C ((denominator n / p^e : ℕ) : ZMod p) * X^(p^e) := by
  let q := p^e
  let D := denominator n
  have hq : 0 < q := Nat.pow_pos hp.pos
  have hqD : q ∣ D := dvd_bandLCM n q hq hl
  have hmax : ¬ p^(e+1) ∣ D := prime_pow_not_dvd_bandLCM hp (by omega) (by
    rw [pow_succ']
    exact hu.trans_le (Nat.mul_le_mul_right _ hp.two_le))
  have hc : ((D / q : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, prime_dvd_quotient_iff_not_pow_dvd hp hqD hmax hqD]
    exact not_not_intro dvd_rfl
  refine ⟨hc, ?_⟩
  have hcD : (D : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p he.ne').trans hqD)
  change (integralPoly n D).map _ = C ((D / q : ℕ) : ZMod p) * X^q
  have mapC (a : ℕ) : (C (a : ℤ)).map (Int.castRingHom (ZMod p)) = C (a : ZMod p) := by
    rw [Polynomial.map_C, map_natCast]
  simp only [integralPoly, Polynomial.map_add, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, mapC]
  rw [hcD, C_0, zero_add, Finset.sum_eq_single (q-1)]
  · rw [Nat.sub_add_cancel hq]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    have hiD : i+1 ∣ D := dvd_bandLCM n (i+1) (by omega) (by omega)
    have hzero : ((D / (i+1) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, prime_dvd_quotient_iff_not_pow_dvd hp hqD hmax hiD]
      intro hdiv
      have hh : i + 1 < 2 * q := (Nat.succ_le_of_lt hi').trans_lt hu
      have h := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero i) hdiv hh
      omega
    rw [hzero, C_0, zero_mul]
  · intro hm
    exact (hm (Finset.mem_range.mpr (show q-1 < n by change q ≤ n at hl; omega))).elim

/-- The product of all conductor resultants has the same nonzero square
residue at every first-band prime, including primes dividing the degree. -/
theorem conductor_residue {p e n : ℕ} (hp : p.Prime) (he : 0 < e)
    (hl : p^e ≤ n) (hu : n < 2*p^e) (ho : Odd n) :
    (conductorProduct n : ZMod p) = ((denominator n / p^e : ℕ) : ZMod p)^(n-1) ∧
    (conductorProduct n : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let A := integralPoly n (denominator n)
  let K := ZMod p
  let c : K := ((denominator n / p^e : ℕ) : K)
  have hn : 0 < n := (Nat.pow_pos hp.pos).trans_le hl
  obtain ⟨hc, hmap⟩ := first_digit hp he hl hu
  have hres : conductorProduct n = (geomPoly ℤ n).resultant A (n-1) A.natDegree := by
    have hprod : ∏ i ∈ n.divisors.erase 1, (cyclotomic i ℤ).leadingCoeff ≠ 0 := by
      simp [(cyclotomic.monic _ ℤ).leadingCoeff]
    unfold conductorProduct
    rw [← resultant_prod_left _ _ _ _ hprod le_rfl, prod_cyclotomic_eq_geom_sum hn ℤ]
    change (geomPoly ℤ n).resultant A (geomPoly ℤ n).natDegree A.natDegree = _
    rw [natDegree_geomPoly ℤ hn]
  have hdeg : (C c * X^(p^e) : K[X]).natDegree = p^e := by
    rw [natDegree_C_mul hc, natDegree_X_pow]
  have hle : p^e ≤ A.natDegree := by
    have h : ((integralPoly n (denominator n)).map (Int.castRingHom K)).natDegree ≤
        A.natDegree := natDegree_map_le
    rwa [hmap, hdeg] at h
  have htop : (geomPoly K n).coeff (n-1) = 1 := by
    rw [← natDegree_geomPoly K hn, coeff_natDegree]
    exact (monic_geom_sum_X hn.ne' : (geomPoly K n).Monic).leadingCoeff
  have heq : (conductorProduct n : K) = c^(n-1) := by
    change Int.castRingHom K (conductorProduct n) = _
    rw [hres, ← resultant_map_map, geomPoly_map]
    change (geomPoly K n).resultant ((integralPoly n (denominator n)).map _) (n-1) A.natDegree = _
    rw [hmap]
    have hdrop := resultant_add_right_deg (geomPoly K n) (C c * X^(p^e))
      (n-1) (p^e) (A.natDegree - p^e) hdeg.le
    rw [Nat.add_sub_of_le hle, htop, one_pow, one_mul] at hdrop
    rw [hdrop, resultant_C_mul_right, resultant_geomPoly_X_pow_odd K ho, mul_one]
  exact ⟨heq, heq ▸ pow_ne_zero _ hc⟩

/-- Over the integers the square cofactor cancels before reduction mod `p`. -/
theorem cofactor_product_square {d t n : ℕ} (hnt : n = d*t^2) (h4 : n % 4 = 1)
    (hdisc : IsSquare (truncatedLog n).discr) : IsSquare ((d : ℤ) * conductorProduct n) := by
  obtain ⟨a, ha⟩ := hdisc
  have ht : t ≠ 0 := by rintro rfl; simp [hnt] at h4
  have hd : d ≠ 0 := by rintro rfl; simp [hnt] at h4
  let j := n / 4
  have hj : n = 4*j + 1 := by dsimp [j]; omega
  have he : n*(n-1)/2 = 2*(n*j) := by
    rw [show n-1 = (2*j)*2 by omega, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
    ring
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(denominator n : ℚ)^(2*j) * a / t, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, conductorProduct_eq_actual_discriminant (by omega),
    he, pow_mul, neg_one_sq, one_pow, one_mul, ha, show n-1 = 2*j+2*j by omega, pow_add]
  have hq : (n : ℚ) = (d : ℚ)*(t : ℚ)^2 := by exact_mod_cast hnt
  rw [hq]
  field_simp [Nat.cast_ne_zero.mpr hd, Nat.cast_ne_zero.mpr ht]

/-- Cancelling the entire square cofactor over the rationals first also
detects a nonsquare residue when the prime divides that cofactor. -/
theorem cofactor_square_mod {p e d t n : ℕ} (hp : p.Prime) (he : 0 < e)
    (hl : p^e ≤ n) (hu : n < 2*p^e) (hnt : n = d*t^2) (h4 : n % 4 = 1)
    (hdisc : IsSquare (truncatedLog n).discr) : IsSquare (d : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let R := conductorProduct n
  let c : ZMod p := ((denominator n / p^e : ℕ) : ZMod p)
  have hR := (conductor_residue hp he hl hu (Nat.odd_iff.mpr (by omega))).1
  obtain ⟨z,hz⟩ := cofactor_product_square hnt h4 hdisc
  have hc0 : c ≠ 0 := (first_digit hp he hl hu).1
  let j := (n-1)/2
  have hj : n-1 = j+j := by dsimp [j]; omega
  have hmod := congrArg (Int.castRingHom (ZMod p)) hz
  change (((d : ℤ)*R : ℤ) : ZMod p) = ((z*z : ℤ) : ZMod p) at hmod
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul] at hmod
  change (d : ZMod p)*(conductorProduct n : ZMod p) = (z : ZMod p)*(z : ZMod p) at hmod
  rw [hR, hj, pow_add] at hmod
  refine ⟨(z : ZMod p)/c^j, ?_⟩
  field_simp [pow_ne_zero j hc0]
  linear_combination hmod

/-- All odd bases split in the quadratic field `ℚ(√d)`, including `p ∣ t`. -/
theorem split_base {p e d t n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hl : p^e ≤ n) (hu : n < 2*p^e) (hnt : n = d*t^2) (hs : Squarefree d)
    (h4 : n % 4 = 1) (hd4 : d % 4 = 1) (hdisc : IsSquare (truncatedLog n).discr) :
    ¬ p ∣ d ∧ jacobiSym (p : ℤ) d = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := conductorProduct n
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hR0 := (conductor_residue hp he hl hu ho).2
  obtain ⟨z,hz⟩ := cofactor_product_square hnt h4 hdisc
  have hf : R.natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h =>
      hR0 ((ZMod.intCast_zmod_eq_zero_iff_dvd R p).mpr (Int.natCast_dvd.mpr h)))
  have hRpos : R.natAbs ≠ 0 := by
    intro h
    exact hR0 (by rw [show conductorProduct n = 0 from Int.natAbs_eq_zero.mp h, Int.cast_zero])
  have hnd : ¬ p ∣ d := by
    intro hpd
    have h := congrArg (fun v : ℤ => v.natAbs.factorization p) hz
    change (((d : ℤ)*R).natAbs.factorization p) = (z*z).natAbs.factorization p at h
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.factorization_mul hs.ne_zero hRpos,
      Finsupp.add_apply, Nat.factorization_eq_one_of_squarefree hs hp hpd, hf, add_zero,
      ← pow_two, Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, two_nsmul] at h
    omega
  have hd0 : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  refine ⟨hnd,?_⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four'
    (hp.eq_two_or_odd'.resolve_left hp2) hd4, ← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff' p hd0).mpr (cofactor_square_mod hp he hl hu hnt h4 hdisc)

open EffectiveGrhNonsquare

private theorem character_odd_pow {p e d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd4 : d % 4 = 1) : kroneckerQuad d (p^e) = (jacobiSym (p : ℤ) d)^e := by
  have hn : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hv : (p^e).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow h)).symm)
  simp only [kroneckerQuad, hn, ↓reduceIte, hv, pow_zero, Nat.div_one, one_mul]
  rw [jacobiSym.pow_right, jacobiSym.quadratic_reciprocity_one_mod_four hd4
    (hp.eq_two_or_odd'.resolve_left hp2)]

/-- The character at the only dyadic power in the first band. -/
theorem character_two_pow (d e : ℕ) :
    kroneckerQuad d (2^e) = (if d % 8 = 1 then (1 : ℤ) else -1)^e := by
  have h0 : (2:ℕ)^e ≠ 0 := pow_ne_zero _ (by decide)
  simp only [kroneckerQuad, h0, ↓reduceIte, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same, Nat.div_self (Nat.pos_of_ne_zero h0), jacobiSym.one_right, mul_one]

/-- Any real weights are allowed. Under a square discriminant the first-band
character deficit is concentrated at the single power of two. -/
theorem weighted_defect {d t n : ℕ} (w : ℕ → ℝ) (hn : 2 ≤ n)
    (hnt : n = d*t^2) (hs : Squarefree d) (h4 : n % 4 = 1) (hd4 : d % 4 = 1)
    (hdisc : IsSquare (truncatedLog n).discr) :
    ∑ k ∈ Finset.Ioc (n/2) n, w k * (1 - (kroneckerQuad d k : ℝ)) * Λ k =
      w (2^(Nat.log 2 n)) *
        (1 - ((if d % 8 = 1 then (1 : ℤ) else -1)^(Nat.log 2 n) : ℤ)) * Real.log 2 := by
  let E := Nat.log 2 n
  have hE : 0 < E := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (by simpa using hn)
  have hQ : 2^E ∈ Finset.Ioc (n/2) n := by
    have h₁ := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have h₂ := Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) n
    rw [pow_succ'] at h₂
    exact Finset.mem_Ioc.mpr ⟨by change n/2 < 2^(Nat.log 2 n); omega,h₁⟩
  rw [Finset.sum_eq_single (2^E)]
  · rw [character_two_pow, ArithmeticFunction.vonMangoldt_apply_pow hE.ne',
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
  · intro k hk hneq
    by_cases hpp : IsPrimePow k
    · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff k).mp hpp
      obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hk
      have hu : n < 2*p^e := by omega
      have hp2 : p ≠ 2 := by
        rintro rfl
        have h := Nat.log_eq_of_pow_le_of_lt_pow hhi (by simpa [pow_succ'] using hu)
        exact hneq (congrArg (fun j => 2^j) h.symm)
      have hsplit := (split_base hp hp2 he hhi hu hnt hs h4 hd4 hdisc).2
      rw [character_odd_pow hp hp2 hd4, hsplit, one_pow, Int.cast_one, sub_self, mul_zero, zero_mul]
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
  · exact fun h => (h hQ).elim

/-- In the unsmoothed normalization used by #252 there is no odd
prime-power error. The right side is either zero or `2 log 2`. -/
theorem psi_interval {d t n : ℕ} (hn : 2 ≤ n) (hnt : n = d*t^2) (hs : Squarefree d)
    (h4 : n % 4 = 1) (hd4 : d % 4 = 1) (hdisc : IsSquare (truncatedLog n).discr) :
    2 * (Chebyshev.psi n - Chebyshev.psi ((n:ℝ)/2)) -
        (psiQuad d n - psiQuad d ((n:ℝ)/2)) =
      (1 - ((if d % 8 = 1 then (1 : ℤ) else -1)^(Nat.log 2 n) : ℤ)) * Real.log 2 := by
  have interval (f : ℕ → ℝ) :
      (∑ k ∈ Finset.Ioc 0 n, f k) - ∑ k ∈ Finset.Ioc 0 (n/2), f k =
        ∑ k ∈ Finset.Ioc (n/2) n, f k := by
    rw [← Finset.sum_sdiff_eq_sub (Finset.Ioc_subset_Ioc_right (Nat.div_le_self n 2))]
    congr 1
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have hhalf : ⌊(n:ℝ)/2⌋₊ = n/2 := natFloor_div_two n
  simp only [Chebyshev.psi, psiQuad, Nat.floor_natCast, hhalf, interval, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  convert weighted_defect (fun _ => 1) hn hnt hs h4 hd4 hdisc using 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · ring

/-- A single interval comparison gives the actual symmetric Galois group.
The input uses the two functions of #252 only at `n` and `n/2`. -/
theorem symmetric_of_psi_ne {d t n : ℕ} (hn : 12 ≤ n) (hnt : n = d*t^2)
    (hs : Squarefree d) (h4 : n % 4 = 1) (hd4 : d % 4 = 1)
    (h : 2 * (Chebyshev.psi n - Chebyshev.psi ((n:ℝ)/2)) -
        (psiQuad d n - psiQuad d ((n:ℝ)/2)) ≠
      (1 - ((if d % 8 = 1 then (1 : ℤ) else -1)^(Nat.log 2 n) : ℤ)) * Real.log 2) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare (by omega)
    (fun hdisc => h (psi_interval (by omega) hnt hs h4 hd4 hdisc)) (OddSquare.alternating (Or.inr hn))

/-- At degrees `(p+2)·p^(2a)` with `p ≡ 3 mod 8`, the base `p` alone
certifies every member of the tower, including those divisible by `p²`. -/
theorem three_mod_eight_tower {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) (a : ℕ) :
    ¬ IsSquare (truncatedLog ((p+2)*(p^a)^2)).discr := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpow : p^(2*a+1) = p*(p^a)^2 := by rw [pow_succ', mul_comm 2 a, pow_mul]
  have hq : 0 < (p^a)^2 := pow_pos (pow_pos hp.pos _) _
  have hband : (p+2)*(p^a)^2 < 2*p^(2*a+1) := by
    rw [hpow, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hq
  obtain ⟨j,hj⟩ : Odd (p^a) := (hp.eq_two_or_odd'.resolve_left hp2).pow
  have h4 : ((p+2)*(p^a)^2) % 4 = 1 := by
    rw [hj, show (2*j+1)^2 = 4*(j^2+j)+1 by ring, Nat.mul_mod,
      show (p+2)%4 = 1 by omega, show (4*(j^2+j)+1)%4 = 1 by omega]
  intro hdisc
  have hsq := cofactor_square_mod hp (show 0 < 2*a+1 by omega)
    (show p^(2*a+1) ≤ (p+2)*(p^a)^2 by rw [hpow]; exact Nat.mul_le_mul_right _ (by omega))
    hband (d := p+2) (t := p^a) rfl h4 hdisc
  have htwo : IsSquare (2 : ZMod p) := by simpa using hsq
  have := (ZMod.exists_sq_eq_two_iff hp2).mp htwo
  omega

/-- Every member with positive exponent has the full symmetric group. -/
theorem symmetric_three_mod_eight_tower {p a : ℕ} (hp : p.Prime) (h8 : p % 8 = 3)
    (ha : 0 < a) :
    Nonempty ((truncatedLog ((p+2)*(p^a)^2)).Gal ≃* Equiv.Perm (Fin ((p+2)*(p^a)^2))) := by
  have hp3 : 3 ≤ p := by omega
  have hpa : p ≤ p^a := by simpa using Nat.pow_le_pow_right hp.pos ha
  have hdeg : 12 ≤ (p+2)*(p^a)^2 := by
    have hs : 3^2 ≤ (p^a)^2 := Nat.pow_le_pow_left (hp3.trans hpa) 2
    exact (show 12 ≤ 5*3^2 by decide).trans (Nat.mul_le_mul (by omega) hs)
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare (by omega)
    (three_mod_eight_tower hp h8 _) (OddSquare.alternating (Or.inr hdeg))

end Yamamura.Research.FirstBandCharacter

module

public import Yamamura.Research.OddSquareConductor
public import Yamamura.Research.BandResultants
import all Yamamura.Research.BandResultants
import all Yamamura.Research.OddSquareReduction
public import Yamamura.Research.SecondBandCoefficients
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # Every leading digit, including ramified conductors

The polynomial on the right of the resultant depends only on the base and
the leading digit. No assumption that the local resultant is a unit is made.
-/

@[expose] public section
namespace Yamamura.Research.AllBandConductor

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct

variable {n p b e : ℕ} [hp : Fact p.Prime]

/-- The leading base-p digit is b and the top power is p^e. -/
structure Band (n p b e : ℕ) : Prop where
  exponent : 0 < e
  pos : 0 < b
  small : b < p
  lo : b * p^e ≤ n
  hi : n < (b+1) * p^e

/-- No constant term. The coefficients are defined in the prime field. -/
noncomputable def harmonic (p b : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ i ∈ Finset.range b, C (((i+1 : ℕ) : ZMod p)⁻¹) * X^(i+1)

def scale (n p e : ℕ) : ZMod p := ((denominator n / p^e : ℕ) : ZMod p)

private theorem Band.maximal (h : Band n p b e) : ¬ p^(e+1) ∣ denominator n := by
  apply prime_pow_not_dvd_bandLCM hp.out (by omega)
  rw [pow_succ, mul_comm]
  exact h.hi.trans_le (Nat.mul_le_mul_right _ h.small)

private theorem Band.top (h : Band n p b e) : p^e ∣ denominator n :=
  dvd_bandLCM n _ (Nat.pow_pos hp.out.pos)
    ((Nat.le_mul_of_pos_left _ h.pos).trans h.lo)

theorem Band.scale_ne_zero (h : Band n p b e) : scale n p e ≠ 0 := by
  intro hz
  exact (prime_dvd_quotient_iff_not_pow_dvd hp.out h.top h.maximal h.top).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hz) dvd_rfl

/-- One Frobenius power accounts for all missing coefficients, in any band. -/
theorem Band.reduce (h : Band n p b e) :
    (integralPoly n (denominator n)).map (Int.castRingHom (ZMod p)) =
      (C (scale n p e) * harmonic p b)^(p^e) := by
  let L := denominator n
  let q := p^e
  have hq : 0 < q := Nat.pow_pos hp.out.pos
  have hz : (L : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p h.exponent.ne').trans h.top)
  have hl (i : ℕ) (hi : i < b) : (i+1)*q ≤ n := (Nat.mul_le_mul_right q hi).trans h.lo
  unfold integralPoly harmonic
  simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  simp only [map_natCast]
  change C (L : ZMod p) + (∑ i ∈ Finset.range n, C ((L/(i+1) : ℕ) : ZMod p) * X^(i+1)) = _
  rw [hz, C_0, zero_add, Finset.mul_sum, sum_pow_char_pow p e]
  symm
  refine Finset.sum_of_injOn (fun i => (i+1)*q-1) ?_ ?_ ?_ ?_
  · intro i _ j _ hij
    have hi : 0 < (i+1)*q := Nat.mul_pos (by omega) hq
    have hj : 0 < (j+1)*q := Nat.mul_pos (by omega) hq
    change (i+1)*q-1 = (j+1)*q-1 at hij
    have heq : i+1 = j+1 := Nat.mul_right_cancel hq (by omega)
    omega
  · intro i hi
    exact Finset.mem_range.mpr (by
      have := hl i (Finset.mem_range.mp hi)
      have : 0 < (i+1)*q := Nat.mul_pos (by omega) hq
      change (i+1)*q-1 < n
      omega)
  · intro i hi hoff
    have hi' := Finset.mem_range.mp hi
    have hnq : ¬ q ∣ i+1 := by
      rintro ⟨j,hj⟩
      rw [mul_comm] at hj
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj
      have hjb : j < b+1 := Nat.lt_of_mul_lt_mul_right
        (show j*q < (b+1)*q by rw [← hj]; exact lt_of_le_of_lt hi' h.hi)
      exact hoff ⟨j-1, Finset.mem_range.mpr (by omega), by
        change (j-1+1)*q-1 = i
        rw [Nat.sub_add_cancel (by omega), ← hj, Nat.add_sub_cancel]⟩
    have hz' : ((L/(i+1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      ((prime_dvd_quotient_iff_not_pow_dvd hp.out h.top h.maximal
        (dvd_bandLCM n (i+1) (by omega) hi')).mpr hnq)
    rw [hz', C_0, zero_mul]
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hi0 : 0 < (i+1)*q := Nat.mul_pos (by omega) hq
    have hiu : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hi' h.small)
    have hc : L/q = L/((i+1)*q) * (i+1) := by
      apply Nat.eq_of_mul_eq_mul_right hq
      rw [Nat.div_mul_cancel h.top, mul_assoc]
      exact (Nat.div_mul_cancel (dvd_bandLCM n _ hi0 (hl i hi'))).symm
    have hv : scale n p e * ((i+1 : ℕ) : ZMod p)⁻¹ = ((L/((i+1)*q) : ℕ) : ZMod p) := by
      change ((L/q : ℕ) : ZMod p) * _ = _
      rw [hc, Nat.cast_mul, mul_inv_cancel_right₀ hiu]
    rw [← mul_assoc, ← C_mul, hv, mul_pow, ← C_pow, ZMod.pow_card_pow, ← pow_mul,
      Nat.sub_add_cancel hi0]


private theorem harmonic_ne_zero (hb : 0 < b) : harmonic p b ≠ 0 := by
  have hcoeff : (harmonic p b).coeff 1 = 1 := by
    unfold harmonic
    rw [← lcoeff_apply, map_sum, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [lcoeff_apply, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · exact fun h => (h (Finset.mem_range.mpr hb)).elim
  intro hz
  simp [hz] at hcoeff

/-- Exact transfer for an arbitrary monic test polynomial, even with
shared roots or repeated factors after reduction. -/
theorem Band.resultant (h : Band n p b e) {f : ℤ[X]} (hf : f.Monic) :
    ((f.resultant (integralPoly n (denominator n)) : ℤ) : ZMod p) =
      (scale n p e)^f.natDegree *
        (f.map (Int.castRingHom (ZMod p))).resultant (harmonic p b) := by
  let A := integralPoly n (denominator n)
  let φ := Int.castRingHom (ZMod p)
  let g := f.map φ
  let B := C (scale n p e) * harmonic p b
  have hB : B ≠ 0 := mul_ne_zero (C_ne_zero.mpr h.scale_ne_zero) (harmonic_ne_zero h.pos)
  have hdeg : B.natDegree = (harmonic p b).natDegree := natDegree_C_mul h.scale_ne_zero
  have heq : A.map φ = B^(p^e) := h.reduce
  have hle : (B^(p^e)).natDegree ≤ A.natDegree := by
    rw [← heq]
    exact natDegree_map_le
  have hpad := resultant_add_right_deg g (B^(p^e)) g.natDegree (B^(p^e)).natDegree
    (A.natDegree-(B^(p^e)).natDegree) le_rfl
  have hm : g.Monic := hf.map φ
  rw [Nat.add_sub_of_le hle, hm.coeff_natDegree, one_pow, one_mul] at hpad
  change φ (f.resultant A) = _ * g.resultant _
  rw [← resultant_map_map, heq, ← hf.natDegree_map φ, hpad, resultant_pow_right (f := g) (g := B) (m := g.natDegree) (n := p^e) le_rfl
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hB)), ZMod.pow_card_pow, hdeg]
  exact resultant_C_mul_right _ _ _ _ _


private theorem remove_even_power {x y : ZMod p} {a : ℕ} (hx : x ≠ 0) (ha : Even a) :
    IsSquare (x^a * y) ↔ IsSquare y := by
  have hs : IsSquare (x^a) := by
    obtain ⟨k, rfl⟩ := ha
    exact ⟨x^k, pow_add _ _ _⟩
  exact ⟨fun h => by simpa only [mul_div_cancel_left₀ _ (pow_ne_zero a hx)] using h.div hs,
    hs.mul⟩

/-- A simultaneous test for a freely chosen subset of the conductors.
No splitting condition on p is needed. -/
theorem Band.subproduct (h : Band n p b e) (S : Finset ℕ) (hS : ∀ d ∈ S, 2 < d) :
    IsSquare (((∏ d ∈ S, (cyclotomic d ℤ).resultant
      (integralPoly n (denominator n)) : ℤ) : ZMod p)) ↔
    IsSquare (∏ d ∈ S, (cyclotomic d (ZMod p)).resultant (harmonic p b)) := by
  have hs : ∏ d ∈ S, (cyclotomic d ℤ).leadingCoeff ≠ 0 := by
    simp [(cyclotomic.monic _ ℤ).leadingCoeff]
  have ht : ∏ d ∈ S, (cyclotomic d (ZMod p)).leadingCoeff ≠ 0 := by
    simp [(cyclotomic.monic _ (ZMod p)).leadingCoeff]
  have he : Even (∏ d ∈ S, cyclotomic d ℤ).natDegree := by
    rw [natDegree_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℤ)]
    apply Finset.even_sum
    intro d hd
    rw [natDegree_cyclotomic]
    exact Nat.totient_even (hS d hd)
  rw [← resultant_prod_left _ _ _ _ hs le_rfl, ← resultant_prod_left _ _ _ _ ht le_rfl,
    h.resultant (monic_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℤ)),
    remove_even_power h.scale_ne_zero he]
  have hm : (∏ d ∈ S, cyclotomic d ℤ).map (Int.castRingHom (ZMod p)) =
      ∏ d ∈ S, cyclotomic d (ZMod p) := by
    rw [Polynomial.map_prod]
    simp only [map_cyclotomic]
  rw [hm]

/-- The short polynomial is the same for every divisor of the degree. -/
noncomputable def test (p b d : ℕ) [Fact p.Prime] : ZMod p :=
  (geomPoly (ZMod p) d).resultant (harmonic p b)

/-- Transfer the full product over nontrivial divisors of d, keeping n
as the degree of the cleared logarithm. In particular d may be n. -/
theorem Band.packet (h : Band n p b e) {d : ℕ} (hd : Odd d) :
    IsSquare (((∏ j ∈ d.divisors.erase 1, (cyclotomic j ℤ).resultant
      (integralPoly n (denominator n)) : ℤ) : ZMod p)) ↔ IsSquare (test p b d) := by
  have hd0 : 0 < d := hd.pos
  have hs : ∏ j ∈ d.divisors.erase 1, (cyclotomic j ℤ).leadingCoeff ≠ 0 := by
    simp [(cyclotomic.monic _ ℤ).leadingCoeff]
  have he : Even (geomPoly ℤ d).natDegree := by
    rw [natDegree_geomPoly ℤ hd0]
    obtain ⟨k,rfl⟩ := hd
    exact ⟨k, by omega⟩
  rw [← resultant_prod_left _ _ _ _ hs le_rfl, prod_cyclotomic_eq_geom_sum hd0 ℤ]
  change IsSquare (((geomPoly ℤ d).resultant (integralPoly n (denominator n)) : ℤ) : ZMod p) ↔ _
  rw [h.resultant (f := geomPoly ℤ d) (monic_geom_sum_X hd0.ne'), remove_even_power h.scale_ne_zero he]
  have hm : (geomPoly ℤ d).map (Int.castRingHom (ZMod p)) = geomPoly (ZMod p) d := by
    unfold geomPoly
    rw [Polynomial.map_sum]
    simp
  rw [hm]
  rfl


theorem Band.nonsquare {m : ℕ} (h : Band (m^2) p b e) (ho : Odd m)
    (ht : ¬ IsSquare (test p b (m^2))) : ¬ IsSquare (truncatedLog (m^2)).discr := by
  intro hd
  obtain ⟨x, hx⟩ := Rat.isSquare_intCast_iff.mp
    (conductorProduct_isSquare_of_discr_isSquare (pow_two m) ho hd)
  apply ht
  apply (h.packet (ho.pow (n := 2))).mp
  change IsSquare ((conductorProduct (m^2) : ℤ) : ZMod p)
  exact ⟨(x : ZMod p), by rw [hx, Int.cast_mul]⟩

/-- A ramified lift adds the extra factor coming from the root 1. -/
theorem test_lift {d : ℕ} (hd : 0 < d) (a : ℕ) :
    test p b (d*p^a) = test p b d * (harmonic p b).eval 1 ^ (p^a-1) := by
  let F := geomPoly (ZMod p) d
  let L := X - C (1 : ZMod p)
  let H := harmonic p b
  have hp0 : 0 < p^a := Nat.pow_pos hp.out.pos
  have hl : L ≠ 0 := X_sub_C_ne_zero _
  have hf : F.Monic := monic_geom_sum_X hd.ne'
  have hg : geomPoly (ZMod p) (d*p^a) = F^(p^a) * L^(p^a-1) := by
    apply mul_left_cancel₀ hl
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp0, ← mul_pow, mul_comm F,
      show L = X-1 by simp [L], X_sub_one_mul_geomPoly]
    unfold F
    rw [X_sub_one_mul_geomPoly, sub_pow_char_pow _ _ a, one_pow, ← pow_mul]
  unfold test
  rw [hg, natDegree_mul (pow_ne_zero _ hf.ne_zero) (pow_ne_zero _ hl),
    resultant_mul_left _ _ _ _ le_rfl,
    resultant_pow_left (f := F) (m := p^a) (g := H) (n := H.natDegree)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero)) le_rfl,
    resultant_pow_left (f := L) (m := p^a-1) (g := H) (n := H.natDegree)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hl)) le_rfl,
    ZMod.pow_card_pow]
  unfold L
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]


/-- Lift a certificate throughout the tower. The condition at 1 is
essential for a nontrivial lift, as the exact formula above shows. -/
theorem Band.tower {m : ℕ} (h : Band (m^2) p b e) (hm : 3 ≤ m) (ho : Odd m) (hp2 : 2 < p)
    (hu : (harmonic p b).eval 1 ≠ 0) (ht : ¬ IsSquare (test p b (m^2))) (a : ℕ) :
    ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
      Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  have heq : (m*p^a)^2 = m^2 * p^(a*2) := by rw [mul_pow, pow_mul]
  have hpos : 0 < p^(a*2) := Nat.pow_pos hp.out.pos
  have h' : Band ((m*p^a)^2) p b (e+a*2) := by
    rw [heq]
    refine ⟨Nat.add_pos_left h.exponent _, h.pos, h.small, ?_, ?_⟩
    · rw [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_right _ h.lo
    · rw [pow_add, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right h.hi hpos
  have hop := hp.out.odd_of_ne_two (by omega)
  have ht' : ¬ IsSquare (test p b ((m*p^a)^2)) := by
    have he : Even (p^(a*2)-1) := by
      obtain ⟨k,hk⟩ := hop.pow (n := a*2)
      exact ⟨k, by omega⟩
    rw [heq, test_lift (Nat.pow_pos (by omega)) (a*2), mul_comm, remove_even_power hu he]
    exact ht
  have hn := h'.nonsquare (ho.mul hop.pow) ht'
  exact ⟨hn, (OddSquare.galois_iff
    (hm.trans (Nat.le_mul_of_pos_right m (Nat.pow_pos hp.out.pos)))).mpr hn⟩

/-- Local survivors, including primes at which the test vanishes. -/
def Survives (m : ℕ) : Prop :=
  ∀ (p b e : ℕ) [Fact p.Prime], Band (m^2) p b e → IsSquare (test p b (m^2))

theorem symmetric_iff_survives :
    (∀ m : ℕ, 3 ≤ m → m % 2 = 1 →
      Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2)))) ↔
    (∀ m : ℕ, OddSquare.Residual m → Survives m →
      ¬ IsSquare (truncatedLog (m^2)).discr) := by
  rw [OddSquare.symmetric_iff_residual]
  refine ⟨fun h m hm _ => h m hm, ?_⟩
  intro h m hm hd
  apply h m hm _ hd
  intro p b e hp' hb
  exact of_not_not fun ht => hb.nonsquare (Nat.odd_iff.mpr hm.2.1) ht hd


private theorem monic_congr {U f r : (ZMod p)[X]} (hu : U.Monic) (he : U ∣ f-r) :
    U.resultant f = U.resultant r := by
  obtain ⟨q,hq⟩ := he
  let N := f.natDegree + r.natDegree + q.natDegree + U.natDegree
  have pad (a : (ZMod p)[X]) (ha : a.natDegree ≤ N) :
      U.resultant a U.natDegree N = U.resultant a := by
    have h := resultant_add_right_deg U a U.natDegree a.natDegree (N-a.natDegree) le_rfl
    rwa [Nat.add_sub_of_le ha, hu.coeff_natDegree, one_pow, one_mul] at h
  rw [← pad f (by unfold N; omega), ← pad r (by unfold N; omega), sub_eq_iff_eq_add'.mp hq,
    resultant_add_mul_right _ _ _ _ _ (by unfold N; omega) le_rfl]

/-- Certificate using only a monic associate and a remainder. Taking
r = G_d %ₘ U makes the Sylvester matrix size at most 2b−1. -/
theorem compressed {d : ℕ} (hd : Odd d) {c : ZMod p} (hc : c ≠ 0)
    {U r : (ZMod p)[X]} (hu : U.Monic) (hh : harmonic p b = C c * U)
    (hr : U ∣ geomPoly (ZMod p) d - r) :
    IsSquare (test p b d) ↔ IsSquare (U.resultant r) := by
  have he : Even (geomPoly (ZMod p) d).natDegree := by
    rw [natDegree_geomPoly _ hd.pos]
    obtain ⟨k,rfl⟩ := hd
    exact ⟨k, by omega⟩
  unfold test
  rw [hh, natDegree_C_mul hc, resultant_C_mul_right, remove_even_power hc he, resultant_comm,
    (he.mul_right _).neg_one_pow, one_mul, monic_congr hu hr]

/-- The remainder test works in nonsplit and nonreduced quotients too. -/
theorem remainder_test {d : ℕ} (hb : 0 < b) (hd : Odd d) :
    let H := harmonic p b
    let U := H * C H.leadingCoeff⁻¹
    IsSquare (test p b d) ↔ IsSquare (U.resultant (geomPoly (ZMod p) d %ₘ U)) := by
  let H := harmonic p b
  let U := H * C H.leadingCoeff⁻¹
  have hh : H ≠ 0 := harmonic_ne_zero hb
  have hc := leadingCoeff_ne_zero.mpr hh
  have he : H = C H.leadingCoeff * U := by
    unfold U
    rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
  refine compressed hd hc (monic_mul_leadingCoeff_inv hh) he ?_
  exact ⟨_, sub_eq_iff_eq_add'.mpr (modByMonic_add_div _ _).symm⟩

end Yamamura.Research.AllBandConductor

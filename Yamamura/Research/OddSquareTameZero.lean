module

public import Yamamura.Research.OddSquareReduction
import all Yamamura.Research.OddSquareReduction
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # A simple zero in the second band

At a common root modulo p, a stationary second polynomial needs no
correction to its value modulo p² when we lift the first polynomial.
The other factor of the resultant only has to be a unit modulo p.
-/

public section

namespace Yamamura.Research.OddSquare.TameZero

open Polynomial

private theorem linear_step (F : ℤ[X]) (z u p : ℤ) :
    p ^ 2 ∣ F.eval (z + p*u) - (F.eval z + F.derivative.eval z * (p*u)) := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (F - C (F.eval z)) z by simp [IsRoot])
  have hd := congrArg (fun f : ℤ[X] => eval z (derivative f)) hQ
  simp [derivative_mul] at hd
  have hv := congrArg (eval (z+p*u)) hQ
  simp only [eval_sub, eval_C, eval_mul, eval_X, add_sub_cancel_left] at hv
  obtain ⟨b,hb⟩ := sub_dvd_eval_sub (z+p*u) z Q
  rw [add_sub_cancel_left] at hb
  refine ⟨u^2*b, ?_⟩
  rw [hd]
  linear_combination hv + p*u*hb

private theorem lift_root {p : ℕ} [Fact p.Prime] {G : ℤ[X]} {z : ℤ}
    (hz : (p : ℤ) ∣ G.eval z) (hs : ((G.derivative.eval z : ℤ) : ZMod p) ≠ 0) :
    ∃ t : ℤ, (p : ℤ) ∣ t - z ∧ (p : ℤ)^2 ∣ G.eval t := by
  obtain ⟨b,hb⟩ := hz
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective (-(b : ZMod p) / ((G.derivative.eval z : ℤ) : ZMod p))
  have hc : (p : ℤ) ∣ b + G.derivative.eval z * u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, hu,
      mul_div_cancel₀ _ hs, add_neg_cancel]
  refine ⟨z+p*u, by rw [add_sub_cancel_left]; exact dvd_mul_right _ _, ?_⟩
  apply (dvd_sub_left ?_).mp (linear_step G z u p)
  rw [hb, show (p : ℤ)*b + G.derivative.eval z * (p*u) =
    p * (b + G.derivative.eval z * u) by ring, pow_two]
  exact mul_dvd_mul_left _ hc

private theorem coprime_linear {K : Type*} [Field K] {Q : K[X]} {x : K}
    (h : Q.eval x ≠ 0) : IsCoprime Q (X - C x) := by
  obtain ⟨D, hD⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (Q - C (Q.eval x)) x by simp [IsRoot])
  refine ⟨C (Q.eval x)⁻¹, -C (Q.eval x)⁻¹ * D, ?_⟩
  calc
    _ = C (Q.eval x)⁻¹ * (Q - (X - C x) * D) := by ring
    _ = 1 := by rw [← hD, sub_sub_cancel, ← C_mul, inv_mul_cancel₀ h, C_1]

private theorem cofactor_unit {p : ℕ} [Fact p.Prime] {G A Q : ℤ[X]} {z : ℤ}
    {n : ℕ} (hQ : Q.Monic) (hA : A.natDegree ≤ n)
    (hG : G.map (Int.castRingHom (ZMod p)) =
      (X - C (z : ZMod p)) * Q.map (Int.castRingHom (ZMod p)))
    (hc : ∀ H : (ZMod p)[X], G.map (Int.castRingHom (ZMod p)) =
      (X - C (z : ZMod p)) * H → IsCoprime H (A.map (Int.castRingHom (ZMod p)))) :
    ¬ (p : ℤ) ∣ Q.resultant A Q.natDegree n := by
  let f := Int.castRingHom (ZMod p)
  have ha : (A.map f).natDegree ≤ n := natDegree_map_le.trans hA
  have hn := resultant_ne_zero _ _ (hc _ hG)
  have hd := resultant_add_right_deg (Q.map f) (A.map f) Q.natDegree
    (A.map f).natDegree (n - (A.map f).natDegree) le_rfl
  have ht : (Q.map f).coeff Q.natDegree = 1 := by
    rw [← hQ.natDegree_map f, (hQ.map f).coeff_natDegree]
  rw [Nat.add_sub_of_le ha, ht, one_pow, one_mul] at hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f _ ≠ 0
  rw [← resultant_map_map, hd, ← hQ.natDegree_map f]
  exact hn

/-- An exact first power of p in a stationary value propagates to the
resultant if the first polynomial has a simple root and the remaining
factor is coprime to the second polynomial in the residue field. -/
theorem simple_contact {p : ℕ} [Fact p.Prime] {G A : ℤ[X]} {z : ℤ} {n : ℕ}
    (hg : G.Monic) (hdeg : 0 < G.natDegree) (hA : A.natDegree ≤ n)
    (hz : (p : ℤ) ∣ G.eval z) (hs : ((G.derivative.eval z : ℤ) : ZMod p) ≠ 0)
    (ha : (p : ℤ) ∣ A.eval z) (hd : ¬ (p : ℤ)^2 ∣ A.eval z)
    (hstat : (p : ℤ) ∣ A.derivative.eval z)
    (hc : ∀ H : (ZMod p)[X], G.map (Int.castRingHom (ZMod p)) =
      (X - C (z : ZMod p)) * H → IsCoprime H (A.map (Int.castRingHom (ZMod p)))) :
    (p : ℤ) ∣ G.resultant A G.natDegree n ∧
      ¬ (p : ℤ)^2 ∣ G.resultant A G.natDegree n := by
  obtain ⟨t, ht, ht2⟩ := lift_root hz hs
  have hval : (p : ℤ)^2 ∣ A.eval t - A.eval z := by
    obtain ⟨u,hu⟩ := id ht
    have h := linear_step A z u p
    rw [← hu, add_sub_cancel] at h
    have hm : (p : ℤ)^2 ∣ A.derivative.eval z * (t - z) := by
      rw [pow_two]
      exact mul_dvd_mul hstat ht
    simpa only [← sub_sub, sub_add_cancel] using dvd_add h hm
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (G - C (G.eval t)) t by simp [IsRoot])
  have hmon : Q.Monic := by
    apply (monic_X_sub_C t).of_mul_monic_left
    rw [← hQ]
    exact hg.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg))
  have hdegQ : G.natDegree = (X - C t).natDegree + Q.natDegree := by
    rw [← (monic_X_sub_C t).natDegree_mul hmon, ← hQ, natDegree_sub_C]
  have hu : ¬ (p : ℤ) ∣ Q.resultant A Q.natDegree n := by
    refine cofactor_unit (z := z) hmon hA ?_ hc
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hQ
    have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans ht2)
    have he := (ZMod.intCast_eq_intCast_iff_dvd_sub z t p).mpr ht
    simpa only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_mul,
      Int.coe_castRingHom, hv, C_0, sub_zero, he] using h
  have he : (p : ℤ)^2 ∣ G.resultant A G.natDegree n -
      A.eval t * Q.resultant A Q.natDegree n := by
    let f := Int.castRingHom (ZMod (p^2))
    have hv : f (G.eval t) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      simpa using ht2
    have he : (G - C (G.eval t)).resultant A G.natDegree n =
        A.eval t * Q.resultant A Q.natDegree n := by
      rw [hQ, hdegQ, resultant_mul_left _ _ _ _ hA, natDegree_X_sub_C,
        resultant_X_sub_C_left _ _ _ hA]
    rw [← he, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    change f _ - f _ = 0
    rw [← resultant_map_map, ← resultant_map_map, Polynomial.map_sub, map_C, hv, C_0,
      sub_zero, sub_self]
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp2 := dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)
  have ht' := (dvd_sub_left ha).mp (hp2.trans hval)
  refine ⟨(dvd_sub_left (dvd_mul_of_dvd_left ht' _)).mp (hp2.trans he), ?_⟩
  intro h
  have hprod := (dvd_sub_right h).mp he
  obtain ⟨c,hc'⟩ := ht'
  rw [hc', mul_assoc, pow_two] at hprod
  have hdvd := (mul_dvd_mul_iff_left hp.ne_zero).mp hprod
  have hc'' := (hp.dvd_mul.mp hdvd).resolve_right hu
  apply hd
  apply (dvd_sub_right ?_).mp hval
  rw [hc', pow_two]
  exact mul_dvd_mul_left _ hc''

private theorem geometric_simple {K : Type*} [Field K] {j : ℕ} {x : K}
    (hx : x ≠ 0) (hn : ((2*j+1 : ℕ) : K) ≠ 0) (hz : (bandGeom K j).eval x = 0) :
    (bandGeom K j).derivative.eval x ≠ 0 := by
  have h : bandGeom K j * (X - 1) = X^(2*j+1) - 1 := geom_sum_mul X _
  have hd := congrArg (fun f : K[X] => eval x (derivative f)) h
  intro he
  simp only [derivative_mul, eval_add, eval_mul, hz, he, zero_mul, add_zero,
    derivative_sub, derivative_pow, derivative_one, sub_zero, derivative_X,
    mul_one, eval_C, eval_pow, eval_X] at hd
  exact (mul_ne_zero hn (pow_ne_zero _ hx)) hd.symm

private theorem band_shape {p e n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (he : 0 < e) (hlo : 2*p^e ≤ n) (hhi : n < 3*p^e) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (bandIntegral n (bandLCM n)).map (Int.castRingHom (ZMod p)) =
        (C c * (X * (X - C (-2))))^(p^e) := by
  let c := ((bandLCM n / (2*p^e) : ℕ) : ZMod p)
  have hprime : p.Prime := Fact.out
  have hpos := Nat.pow_pos hprime.pos (n := e)
  have hmax : ¬ p^(e+1) ∣ bandLCM n := by
    apply prime_pow_not_dvd_bandLCM hprime (by omega)
    rw [pow_succ]
    exact hhi.trans_le (by
      rw [mul_comm 3]
      exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨c, ?_, secondBandIntegral_map he hlo hhi (dvd_bandLCM _) hmax⟩
  intro h
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
  exact (prime_dvd_quotient_iff_not_pow_dvd hprime
    (dvd_bandLCM n _ hpos (by omega)) hmax
    (dvd_bandLCM n _ (by omega) hlo)).mp hdiv ⟨2, mul_comm _ _⟩

/-- For every conductor, including those divisible by p, divisibility of the
actual integral resultant depends only on the prime-to-p part of the index. -/
theorem conductor_dvd_iff {p e n d : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (he : 0 < e) (hlo : 2*p^e ≤ n) (hhi : n < 3*p^e) (hd : ¬ p ∣ d) (k : ℕ) :
    (p : ℤ) ∣ (cyclotomic (p^k*d) ℤ).resultant (bandIntegral n (bandLCM n)) ↔
      IsPrimitiveRoot (-2 : ZMod p) d := by
  let f := Int.castRingHom (ZMod p)
  let A := bandIntegral n (bandLCM n)
  let Q := cyclotomic (p^k*d) ℤ
  have hQ : Q.Monic := cyclotomic.monic _ _
  let : NeZero (d : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hd⟩
  have hdeg : (A.map f).natDegree ≤ A.natDegree := natDegree_map_le
  have hr := resultant_add_right_deg (Q.map f) (A.map f) Q.natDegree
    (A.map f).natDegree (A.natDegree - (A.map f).natDegree) le_rfl
  have ht : (Q.map f).coeff Q.natDegree = 1 := by
    rw [← hQ.natDegree_map f, (hQ.map f).coeff_natDegree]
  rw [Nat.add_sub_of_le hdeg, ht, one_pow, one_mul] at hr
  obtain ⟨c,hc,ha⟩ := band_shape hp he hlo hhi
  have heval (x : ZMod p) : (Q.map f).eval x = 0 ↔ IsPrimitiveRoot x d := by
    unfold Q
    rw [map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_prime_pow_mul_iff_of_charP]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f (Q.resultant A) = 0 ↔ _
  rw [← resultant_map_map, hr, ← hQ.natDegree_map f, resultant_eq_zero_iff, ← heval]
  change A.map f = _ at ha
  rw [ha]
  constructor
  · rintro ⟨_, h⟩
    by_contra h₂
    have h₀ : (Q.map f).eval 0 ≠ 0 := by
      intro hz
      exact ((heval _).mp hz).ne_zero (by rintro rfl; exact hd (dvd_zero _)) rfl
    apply h
    apply IsCoprime.pow_right
    apply IsCoprime.mul_right
    · exact ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc, C_1]⟩
    exact IsCoprime.mul_right (by simpa using coprime_linear h₀) (coprime_linear h₂)
  · intro hz
    refine ⟨Or.inl (hQ.map f).ne_zero, ?_⟩
    rintro ⟨a,b,h⟩
    have h' := congrArg (eval (-2 : ZMod p)) h
    have hprime : p.Prime := Fact.out
    simp [hz, hprime.ne_zero] at h'

/-- Thus the top layer of any tame degree in the second band is a unit.
For a prime square this excludes cancellation with the upper layer. -/
theorem top_unit {p e n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (he : 0 < e) (hlo : 2*p^e ≤ n) (hhi : n < 3*p^e) (hn : ¬ p ∣ n) :
    ¬ (p : ℤ) ∣ (cyclotomic n ℤ).resultant (bandIntegral n (bandLCM n)) := by
  have h := conductor_dvd_iff hp he hlo hhi hn 0
  rw [pow_zero, one_mul] at h
  intro hdiv
  have prim := h.mp hdiv
  have hle : p ≤ p^e := Nat.le_pow he
  have hn0 : n ≠ 0 := by omega
  have hd := prim.dvd_of_pow_eq_one (p-1) (ZMod.pow_card_sub_one_eq_one (prim.ne_zero hn0))
  have := Nat.le_of_dvd (by omega) hd
  omega

private theorem prime_power_tame {p e q r : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hq : q.Prime) (hl : 2*p^e ≤ q^r) (hu : q^r < 3*p^e) : ¬ p ∣ q^r := by
  intro hd
  have hprime : p.Prime := Fact.out
  have heq := (Nat.prime_dvd_prime_iff_eq hprime hq).mp (hprime.dvd_of_dvd_pow hd)
  subst q
  have hpos := Nat.pow_pos hprime.pos (n := e)
  by_cases h : r ≤ e
  · have := Nat.pow_le_pow_right hprime.pos h
    omega
  have hle := Nat.pow_le_pow_right hprime.pos (show e+1 ≤ r by omega)
  rw [pow_succ] at hle
  have := Nat.mul_le_mul_left (p^e) (show 3 ≤ p by omega)
  omega

/-- No second-band prime divides the top conductor at a prime-power degree. -/
theorem prime_power_top_unit {p e q r : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hq : q.Prime) (he : 0 < e) (hl : 2*p^e ≤ q^r) (hu : q^r < 3*p^e) :
    ¬ (p : ℤ) ∣ (cyclotomic (q^r) ℤ).resultant (bandIntegral (q^r) (bandLCM (q^r))) :=
  top_unit hp he hl hu (prime_power_tame hp hq hl hu)

/-- Complete second-band support at q². Even a deep zero can occur only
in the q conductor, and is detected by the vanishing of the usual residue. -/
theorem prime_layers {p e q : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hq : q.Prime) (ho : q % 2 = 1) (he : 0 < e) (hl : 2*p^e ≤ q^2) (hu : q^2 < 3*p^e) :
    let A := bandIntegral (q^2) (bandLCM (q^2))
    (¬ (p : ℤ) ∣ (cyclotomic (q^2) ℤ).resultant A) ∧
      ((p : ℤ) ∣ (cyclotomic q ℤ).resultant A ↔ (2 : ZMod p)^(q^2) + 1 = 0) := by
  have ht := prime_power_tame hp hq hl hu
  have htop := prime_power_top_unit hp hq he hl hu
  refine ⟨htop, ?_⟩
  have hd : ¬ p ∣ q := fun h => ht (dvd_pow h (by decide))
  have h := conductor_dvd_iff hp he hl hu hd 0
  rw [pow_zero, one_mul] at h
  rw [h, ← neg_eq_iff_add_eq_zero, ← ((Nat.odd_iff.mpr ho).pow (n := 2)).neg_pow]
  constructor
  · intro hroot
    rw [pow_two q, pow_mul, hroot.pow_eq_one, one_pow]
  intro hroot
  obtain ⟨k,hk,hord⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one hroot)
  have hprim := IsPrimitiveRoot.orderOf (-2 : ZMod p)
  rw [hord] at hprim
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · have hthree : (3 : ZMod p) ≠ 0 := by
      change ((3 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hbad := hprim.pow_eq_one
    rw [pow_zero, pow_one] at hbad
    exfalso
    apply hthree
    linear_combination -hbad
  · rwa [pow_one] at hprim
  · have h' := conductor_dvd_iff hp he hl hu ht 0
    rw [pow_zero, one_mul] at h'
    exact (htop (h'.mpr hprim)).elim

/-- The test reuses the original integer evaluation at −2, even when
−2 itself need not be a root of the geometric polynomial modulo p². -/
theorem exact_one {p e j : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (he : 0 < e)
    (hlo : 2*p^e ≤ 2*j+1) (hhi : 2*j+1 < 3*p^e)
    (htame : ¬ p ∣ 2*j+1) (hz : (2 : ZMod p)^(2*j+1) + 1 = 0)
    (hd : ¬ (p : ℤ)^2 ∣ (bandIntegral (2*j+1) (bandLCM (2*j+1))).eval (-2)) :
    let R := (bandGeom ℤ j).resultant (bandIntegral (2*j+1) (bandLCM (2*j+1)))
      (2*j) (2*j+1)
    (p : ℤ) ∣ R ∧ ¬ (p : ℤ)^2 ∣ R := by
  let K := ZMod p
  let f := Int.castRingHom (ZMod p)
  let n := 2*j+1
  let G := bandGeom ℤ j
  let A := bandIntegral n (bandLCM n)
  have hprime : p.Prime := Fact.out
  obtain ⟨c,hc,ha⟩ := band_shape hp he hlo hhi
  change A.map f = _ at ha
  have hm : G.map f = bandGeom K j := by simp [G, bandGeom, Polynomial.map_sum]
  have ht : (2 : K) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hthree : (3 : K) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hroot : (bandGeom K j).eval (-2) = 0 := by
    have h := geom_sum_mul (-2 : K) n
    have hpow : (-2 : K)^n = -(2^n) := by
      rw [neg_pow, show n = 2*j+1 from rfl, pow_succ (-1 : K), pow_mul (-1 : K) 2 j]
      simp
    have heval : (bandGeom K j).eval (-2) = ∑ i ∈ Finset.range n, (-2 : K)^i := by
      simp [bandGeom, n]
    rw [hpow, ← heval] at h
    apply (mul_eq_zero.mp (show (bandGeom K j).eval (-2) * (-2-1) = 0 by
      rw [h]; change -(2^(2*j+1) : ZMod p) - 1 = 0; linear_combination -hz)).resolve_right
    rw [show (-2 : K)-1 = -3 by ring]
    exact neg_ne_zero.mpr hthree
  have hs := geometric_simple (neg_ne_zero.mpr ht)
    (mt (ZMod.natCast_eq_zero_iff _ _).mp htame) hroot
  have hf : f (-2) = -2 := by simp [f]
  have hG : G.natDegree = 2*j := bandGeom_natDegree _ _
  change (p : ℤ) ∣ G.resultant A (2*j) n ∧ ¬ (p : ℤ)^2 ∣ G.resultant A (2*j) n
  rw [← hG]
  refine simple_contact (z := -2) (monic_geom_sum_X (by omega)) (by omega) ?_ ?_ ?_ ?_ hd ?_ ?_
  · unfold A bandIntegral
    apply natDegree_add_le_of_degree_le (by simp)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Finset.mem_range.mp hi)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (G.eval (-2)) = 0
    rw [← eval_map_apply, hf, hm, hroot]
  · change f (G.derivative.eval (-2)) ≠ 0
    rw [← eval_map_apply, ← derivative_map, hm, hf]
    exact hs
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (A.eval (-2)) = 0
    rw [← eval_map_apply, hf, ha]
    simp [hprime.ne_zero]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (A.derivative.eval (-2)) = 0
    rw [← eval_map_apply, ← derivative_map, ha, derivative_pow]
    simp [Nat.cast_pow, he.ne']
  · intro H hH
    change G.map f = (X - C (f (-2))) * H at hH
    rw [hf, hm] at hH
    have h₀ : H.eval 0 ≠ 0 := by
      have hv : (bandGeom K j).eval 0 = 1 := by simp [bandGeom, geom_sum_succ]
      intro hz'
      rw [hH, eval_mul, hz', mul_zero] at hv
      exact zero_ne_one hv
    have h₂ : H.eval (-2) ≠ 0 := by
      rw [hH, derivative_mul] at hs
      simpa using hs
    rw [ha]
    apply IsCoprime.pow_right
    apply IsCoprime.mul_right
    · exact ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc, C_1]⟩
    · exact IsCoprime.mul_right (by simpa using coprime_linear h₀) (coprime_linear h₂)

/-- A zero of the second-band residue with a nonzero next digit. -/
@[expose] def Witness (m p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ m^2 ∧
    (∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e) ∧
    (2 : ZMod p)^(m^2) + 1 = 0 ∧
    ¬ (p : ℤ)^2 ∣ (bandIntegral (m^2) (bandLCM (m^2))).eval (-2)

theorem Witness.not_detects {m p : ℕ} (h : Witness m p) : ¬ Detects m p := by
  intro hd
  apply hd.2.2.2
  rw [h.2.2.2.2.1, mul_zero]
  exact ⟨0, by simp⟩

theorem Witness.nonsquare {m p : ℕ} (h : Witness m p) (ho : m % 2 = 1) :
    ¬ IsSquare (truncatedLog (m^2)).discr := by
  obtain ⟨hp, h5, ht, ⟨e, he, hl, hu⟩, hz, hd⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let t := m/2
  have hm : m = 2*t+1 := by unfold t; omega
  have hj : m^2 = 2*(2*(t*(t+1)))+1 := by rw [hm]; ring
  refine from_integral hj (even_two_mul _) ?_
  rw [hj] at ht hl hu hz hd
  obtain ⟨hv, hn⟩ := exact_one h5 he hl hu ht hz hd
  rintro ⟨a,ha⟩
  rw [ha, ← pow_two] at hv hn
  exact hn (pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hv) 2)

theorem Witness.symmetric {m p : ℕ} (h : Witness m p) (hm : 3 ≤ m) (ho : m % 2 = 1) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) :=
  (galois_iff hm).mpr (h.nonsquare ho)

/-- Only roots surviving *both* tests need a further argument. -/
theorem symmetric_iff_remaining :
    (∀ m : ℕ, 3 ≤ m → m % 2 = 1 →
      Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2)))) ↔
    (∀ m : ℕ, Residual m → (∀ p, ¬ Witness m p) →
      ¬ IsSquare (truncatedLog (m^2)).discr) := by
  rw [symmetric_iff_residual]
  refine ⟨fun h m hm _ => h m hm, ?_⟩
  intro h m hm
  by_cases hw : ∃ p, Witness m p
  · obtain ⟨p,hp⟩ := hw
    exact hp.nonsquare hm.2.1
  exact h m hm (not_exists.mp hw)

/-- At prime roots the second-band prime is automatically tame. -/
theorem prime_root_obstruction {q p e : ℕ} (hq : q.Prime) (ho : q % 2 = 1)
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (hl : 2*p^e ≤ q^2) (hu : q^2 < 3*p^e)
    (hz : (2 : ZMod p)^(q^2) + 1 = 0) (hs : IsSquare (truncatedLog (q^2)).discr) :
    (p : ℤ)^2 ∣ (bandIntegral (q^2) (bandLCM (q^2))).eval (-2) := by
  let : Fact p.Prime := ⟨hp⟩
  have ht := prime_power_tame hp5 hq hl hu
  by_contra hd
  exact Witness.nonsquare ⟨hp, hp5, ht, ⟨e, he, hl, hu⟩, hz, hd⟩ ho hs

end Yamamura.Research.OddSquare.TameZero

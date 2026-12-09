module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Uniform Sylvester and geometric-sum compression for leading-digit witnesses. -/

@[expose] public section

namespace Yamamura.Research.BandResultantCompression

open Polynomial

/-- The first `d+1` geometric terms, with a monic top coefficient. -/
noncomputable def geom (K : Type*) [CommRing K] (d : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (d+1), X^i

theorem geom_natDegree {K : Type*} [CommRing K] [Nontrivial K] (d : ℕ) :
    (geom K d).natDegree = d := by
  induction d with
  | zero => simp [geom]
  | succ d ih =>
    unfold geom at *
    rw [Finset.sum_range_succ, natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · rw [ih, natDegree_X_pow]
      omega

theorem geom_coeff_top {K : Type*} [CommRing K] (d : ℕ) : (geom K d).coeff d = 1 := by
  simp only [geom, Polynomial.finsetSum_coeff, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Replace the larger polynomial by its monic remainder before taking the
resultant. Both displayed dimensions are bounded by `H.natDegree`.
This preserves singular and repeated-root cases, not only nonzero values. -/
theorem resultant_modByMonic_small {K : Type*} [CommRing K] (H G : K[X])
    (hm : H.Monic) (hle : H.natDegree ≤ G.natDegree) :
    H.resultant G H.natDegree G.natDegree =
      H.resultant (G %ₘ H) H.natDegree H.natDegree := by
  let r := G %ₘ H
  let s := G /ₘ H
  have hs : s.natDegree + H.natDegree ≤ G.natDegree := by
    rw [natDegree_divByMonic G hm]
    omega
  have hr : r.natDegree ≤ H.natDegree := natDegree_modByMonic_le G hm
  have hd : H.natDegree + (G.natDegree - H.natDegree) = G.natDegree := by omega
  have ht : H.coeff H.natDegree = 1 := hm.coeff_natDegree
  calc
    _ = H.resultant (r+H*s) H.natDegree G.natDegree := by rw [show r+H*s = G from modByMonic_add_div G H]
    _ = H.resultant r H.natDegree G.natDegree := by
      exact resultant_add_mul_right _ _ _ _ _ hs le_rfl
    _ = _ := by
      conv_lhs => rw [← hd]
      rw [resultant_add_right_deg _ _ _ _ _ hr, ht, one_pow, one_mul]

/-- Exact forward-resultant transfer for every monic small factor `H`,
assuming only the verified coefficient congruence. -/
theorem compressed_mod_prime {p : ℕ} [Fact p.Prime]
    (d e N : ℕ) (heven : Even d) (H : (ZMod p)[X]) (hm : H.Monic)
    (hHd : H.natDegree ≤ d) (hN : (H.natDegree + 1)*p^e ≤ N)
    (c : ZMod p) (hc : c ≠ 0) (F : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod p)) = (C c * (X*H))^(p^e)) :
    ((F.resultant (geom ℤ d) N d : ℤ) : ZMod p) =
      c^d * H.resultant (geom (ZMod p) d %ₘ H) H.natDegree H.natDegree := by
  let K := ZMod p
  let f := Int.castRingHom K
  let G := geom K d
  let B : K[X] := C c * (X*H)
  have hGd : G.natDegree = d := geom_natDegree d
  have hB : B.natDegree = H.natDegree + 1 := by
    unfold B
    rw [natDegree_C_mul hc, natDegree_mul X_ne_zero hm.ne_zero, natDegree_X, Nat.add_comm]
  have hb0 : B ≠ 0 := ne_zero_of_natDegree_gt (show 0 < B.natDegree by rw [hB]; omega)
  have hpow : (B^(p^e)).natDegree = (H.natDegree+1)*p^e := by rw [natDegree_pow, hB, Nat.mul_comm]
  have hmap : (geom ℤ d).map f = G := by simp [G, geom, Polynomial.map_sum]
  change f (F.resultant (geom ℤ d) N d) = _
  rw [← resultant_map_map, hmap, hF]
  change (B^(p^e)).resultant G N d = _
  have hpad : (B^(p^e)).resultant G N d = B.resultant G B.natDegree d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [← hpow, resultant_add_left_deg _ _ _ _ _ le_rfl,
      (heven.mul_right k).neg_one_pow,
      show G.coeff d = 1 from geom_coeff_top d, one_pow, one_mul, one_mul,
      resultant_pow_left (f:=B) (g:=G) (p^e) d (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb0)) hGd.le]
    exact ZMod.pow_card_pow _
  rw [hpad]
  unfold B
  rw [hB, resultant_C_mul_left]
  congr 1
  have hmul := resultant_mul_left (X : K[X]) H G d hGd.le
  rw [natDegree_X, Nat.add_comm 1 H.natDegree] at hmul
  rw [hmul]
  have hx : (X : K[X]).resultant G 1 d = 1 := by
    have h := resultant_X_pow_left G 1 d hGd.le
    rw [pow_one] at h
    simpa [G, geom, geom_sum_succ] using h
  rw [hx, one_mul]
  change H.resultant G H.natDegree d = H.resultant (G %ₘ H) H.natDegree H.natDegree
  have h := resultant_modByMonic_small H G hm (hGd ▸ hHd)
  rwa [hGd] at h

/-- Independently usable nonsquare transfer at even geometric degree. The tested
residue includes the integer factor `n`, not just the small determinant. -/
theorem nonsquare_of_small_resultant {p : ℕ} [Fact p.Prime]
    (m e N n : ℕ) (H : (ZMod p)[X]) (hm : H.Monic)
    (hHd : H.natDegree ≤ 2*m) (hN : (H.natDegree + 1)*p^e ≤ N)
    (c : ZMod p) (hc : c ≠ 0) (F : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod p)) = (C c * (X*H))^(p^e))
    (hn : ¬ IsSquare ((n : ZMod p) *
      H.resultant (geom (ZMod p) (2*m) %ₘ H) H.natDegree H.natDegree)) :
    ¬ IsSquare ((n : ℤ) * F.resultant (geom ℤ (2*m)) N (2*m)) := by
  intro hs
  obtain ⟨x,hx⟩ := hs.map (Int.castRingHom (ZMod p))
  simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast] at hx
  have h := compressed_mod_prime (2*m) e N (by exact ⟨m, by omega⟩) H hm hHd hN c hc F hF
  rw [h, show c^(2*m) = (c^m)^2 by rw [Nat.mul_comm 2 m, pow_mul]] at hx
  let u : ZMod p := c^m
  have hu : u ≠ 0 := pow_ne_zero _ hc
  apply hn
  refine ⟨x/u, ?_⟩
  field_simp [hu]
  linear_combination hx

/-- One binary digit of the modular geometric-sum recurrence. The pair contains
`X^k` and the sum of its first `k` powers, both reduced modulo `H`. -/
noncomputable def step {K : Type*} [CommRing K] (H : K[X]) (b : Bool)
    (z : K[X] × K[X]) : K[X] × K[X] :=
  let a := (z.1*z.1) %ₘ H
  let s := (z.2+z.1*z.2) %ₘ H
  if b then ((a*X) %ₘ H, (s+a) %ₘ H) else (a,s)

/-- The binary recurrence uses a bounded number of polynomial operations for
each bit, reducing after every product; no inverse of `X−1` is used. -/
noncomputable def fast {K : Type*} [CommRing K] (H : K[X]) (n : ℕ) : K[X] × K[X] :=
  Nat.binaryRec ((1 : K[X]) %ₘ H, 0) (fun b _ z => step H b z) n

private theorem remainder_idem {K : Type*} [CommRing K] (H P : K[X]) (hm : H.Monic) :
    (P %ₘ H) %ₘ H = P %ₘ H := by
  apply modByMonic_eq_of_dvd_sub hm
  rw [modByMonic_eq_sub_mul_div, sub_sub_cancel_left, dvd_neg]
  exact dvd_mul_right _ _

theorem fast_bit {K : Type*} [CommRing K] (H : K[X]) (b : Bool) (n : ℕ) :
    fast H (Nat.bit b n) = step H b (fast H n) := by
  unfold fast
  apply Nat.binaryRec_eq
  left
  have h := Polynomial.mul_modByMonic (1 : K[X]) 1 H
  simp only [mul_one] at h
  simp [step, h.symm]

private theorem mk_remainder {K : Type*} [CommRing K] {H : K[X]} (hm : H.Monic) (P : K[X]) :
    AdjoinRoot.mk H (P %ₘ H) = AdjoinRoot.mk H P := by
  exact AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk H P)

theorem fast_correct_quotient {K : Type*} [CommRing K] (H : K[X]) (hm : H.Monic) (n : ℕ) :
    AdjoinRoot.mk H (fast H n).1 = AdjoinRoot.mk H (X^n) ∧
    AdjoinRoot.mk H (fast H n).2 =
      AdjoinRoot.mk H (∑ i ∈ Finset.range n, X^i) := by
  induction n using Nat.binaryRec with
  | zero => simp [fast, mk_remainder hm]
  | bit b n ih =>
    rw [fast_bit H]
    have hd : (∑ i ∈ Finset.range (2*n), (X : K[X])^i) =
        (∑ i ∈ Finset.range n, X^i) + X^n * (∑ i ∈ Finset.range n, X^i) := by
      rw [two_mul, Finset.sum_range_add, Finset.mul_sum]
      simp only [pow_add]
    cases b
    · simp only [step, Bool.false_eq_true, ite_false, mk_remainder hm, map_mul, map_add,
        Nat.bit_false, ih.1, ih.2, hd]
      rw [two_mul, pow_add, map_mul]
      trivial
    · simp only [step, ite_true, mk_remainder hm, map_mul, map_add,
        Nat.bit_true, ih.1, ih.2, Finset.sum_range_succ _ (2*n), hd]
      simp only [two_mul, pow_add, map_mul, pow_one]
      trivial

theorem fast_second_reduced {K : Type*} [CommRing K] (H : K[X]) (hm : H.Monic) (n : ℕ) :
    (fast H n).2 %ₘ H = (fast H n).2 := by
  induction n using Nat.binaryRec with
  | zero => simp [fast]
  | bit b n ih =>
    rw [fast_bit H]
    cases b <;> simp only [step, Bool.false_eq_true, ite_false, ite_true, remainder_idem H _ hm]

/-- Exact bridge from a binary residue calculation to the small Sylvester
resultant. It works even when the constant term of the reduced geometric
polynomial vanishes or the harmonic factor has repeated roots. -/
theorem fast_geom_remainder {K : Type*} [CommRing K] (H : K[X]) (hm : H.Monic) (d : ℕ) :
    (fast H (d+1)).2 = geom K d %ₘ H := by
  have h := congrArg (AdjoinRoot.modByMonicHom hm) (fast_correct_quotient H hm (d+1)).2
  simpa only [AdjoinRoot.modByMonicHom_mk, fast_second_reduced H hm, geom] using h

/-- Sum of the first `n` powers in an arbitrary commutative semiring. -/
noncomputable def geometric {R : Type*} [CommSemiring R] (x : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, x^i

theorem geometric_add {R : Type*} [CommSemiring R] (x : R) (a b : ℕ) :
    geometric x (a+b) = geometric x a + x^a * geometric x b := by
  unfold geometric
  rw [Finset.sum_range_add, Finset.mul_sum]
  simp only [pow_add]

theorem geometric_mul_of_pow_eq_one {R : Type*} [CommSemiring R]
    (x : R) (T : ℕ) (h : x^T = 1) (k : ℕ) :
    geometric x (T*k) = (k : R) * geometric x T := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    rw [Nat.mul_succ, geometric_add, ih, pow_mul, h, one_pow, one_mul, Nat.cast_succ, add_mul, one_mul]

private theorem mk_geometric {K : Type*} [CommRing K] (H : K[X]) (n : ℕ) :
    AdjoinRoot.mk H (geometric (X : K[X]) n) = geometric (AdjoinRoot.mk H X) n := by
  simp only [geometric, map_sum, map_pow]

/-- A finite-order certificate for `X` in the quotient gives a period for the
geometric remainder without removing repeated roots or `X−1` factors.
The extra characteristic factor is essential when `H` vanishes at one. -/
theorem period_of_pow_dvd {K : Type*} [CommRing K] {p : ℕ} [CharP K p]
    (H : K[X]) (hm : H.Monic) (T : ℕ) (hT : H ∣ (X : K[X])^T-1) (n : ℕ) :
    geometric (X : K[X]) (n+T*p) %ₘ H = geometric (X : K[X]) n %ₘ H := by
  let f := AdjoinRoot.mk H
  let x := f X
  have hx : x^T = 1 := by
    have h := (AdjoinRoot.mk_eq_mk (f:=H)).mpr hT
    simpa only [map_pow, map_one, x, f] using h
  have hp : (p : AdjoinRoot H) = 0 := by
    rw [← map_natCast f p, CharP.cast_eq_zero (K[X]) p, map_zero]
  have hzero : geometric x (T*p) = 0 := by rw [geometric_mul_of_pow_eq_one x T hx p, hp, zero_mul]
  have he : f (geometric X (n+T*p)) = f (geometric X n) := by
    simp only [f, mk_geometric]
    change geometric x (n+T*p) = geometric x n
    rw [geometric_add, hzero, mul_zero, add_zero]
  simpa only [f, AdjoinRoot.modByMonicHom_mk] using congrArg (AdjoinRoot.modByMonicHom hm) he

/-- When `X−1` is coprime to the modulus, the characteristic factor is not
needed in the period. Coprimality, not separability, is the relevant condition. -/
theorem period_of_pow_dvd_of_coprime {K : Type*} [CommRing K]
    (H : K[X]) (hm : H.Monic) (T : ℕ) (hT : H ∣ (X : K[X])^T-1)
    (hc : IsCoprime H (X-1)) (n : ℕ) :
    geometric (X : K[X]) (n+T) %ₘ H = geometric (X : K[X]) n %ₘ H := by
  let f := AdjoinRoot.mk H
  let x := f X
  have hx : x^T = 1 := by
    have h := (AdjoinRoot.mk_eq_mk (f:=H)).mpr hT
    simpa only [map_pow, map_one, x, f] using h
  obtain ⟨a,b,hab⟩ := hc
  have hb := congrArg f hab
  simp only [map_add, map_mul, map_sub, map_one, f, AdjoinRoot.mk_self, mul_zero, zero_add] at hb
  change f b * (x-1) = 1 at hb
  have hz : geometric x T * (x-1) = 0 := by
    have h := geom_sum_mul x T
    rw [hx, sub_self] at h
    exact h
  have hzero : geometric x T = 0 := by
    calc
      _ = geometric x T * (f b * (x-1)) := by rw [hb, mul_one]
      _ = f b * (geometric x T * (x-1)) := by ring
      _ = 0 := by rw [hz, mul_zero]
  have he : f (geometric X (n+T)) = f (geometric X n) := by
    simp only [f, mk_geometric]
    change geometric x (n+T) = geometric x n
    rw [geometric_add, hzero, mul_zero, add_zero]
  simpa only [f, AdjoinRoot.modByMonicHom_mk] using congrArg (AdjoinRoot.modByMonicHom hm) he

/-- Normalize the harmonic polynomial by its last denominator. -/
noncomputable def monicBand (p m : ℕ) : (ZMod p)[X] :=
  C (m : ZMod p) * ∑ j ∈ Finset.range m, C (((j+1 : ℕ) : ZMod p)⁻¹) * X^j

private theorem monicBand_coeff {p m : ℕ} [Fact p.Prime] (i : ℕ) :
    (monicBand p m).coeff i = if i < m then (m : ZMod p) * ((i+1 : ℕ) : ZMod p)⁻¹ else 0 := by
  unfold monicBand
  rw [coeff_C_mul, finsetSum_coeff]
  by_cases h : i < m
  · rw [ite_eq_left h, Finset.sum_eq_single i]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro j _ hj
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hj]
    · simp [h]
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    · simp
    intro j hj
    simp [coeff_C_mul, coeff_X_pow, show i ≠ j by have := Finset.mem_range.mp hj; omega]

theorem nonzero_natCast_of_lt {p i : ℕ} (hi : 0 < i) (hip : i < p) :
    (i : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun h => (not_le_of_gt hip) (Nat.le_of_dvd hi h)

theorem monicBand_monic_degree {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (hmp : m < p) :
    (monicBand p m).Monic ∧ (monicBand p m).natDegree = m-1 := by
  have ht : (monicBand p m).coeff (m-1) = 1 := by
    rw [monicBand_coeff, ite_eq_left (by omega), Nat.sub_add_cancel hm,
       mul_inv_cancel₀ (nonzero_natCast_of_lt hm hmp)]
  have hdeg : (monicBand p m).natDegree = m-1 := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [monicBand_coeff, ite_eq_right (by omega)]
    · apply le_natDegree_of_ne_zero
      rw [ht]
      exact one_ne_zero
  exact ⟨by rw [Monic, leadingCoeff, hdeg, ht], hdeg⟩

theorem band_comp_pow {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X]) (e : ℕ) :
    P.comp (X^(p^e)) = P^(p^e) := by
  have h : iterateFrobenius (ZMod p) p e = RingHom.id _ := by
    ext x
    exact ZMod.pow_card_pow x
  rw [← expand_eq_comp_X_pow,
    ← map_iterateFrobenius_expand p, h, Polynomial.map_id]

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- A singular auxiliary polynomial in the sense of having a repeated root.
The norm need not vanish merely because the harmonic polynomial is inseparable. -/
noncomputable def bandFourSeven : (ZMod 7)[X] :=
  (X-C 3)*(X-C (-1))^2

theorem bandFourSeven_monic : bandFourSeven.Monic :=
  (monic_X_sub_C _).mul ((monic_X_sub_C _).pow _)

theorem bandFourSeven_natDegree : bandFourSeven.natDegree = 3 := by
  unfold bandFourSeven
  rw [natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]

/-- The repeated-root band-four norm is the nonresidue 6, for every odd exponent
of `X` congruent to 3 modulo 6 in the geometric-sum evaluation. -/
theorem bandFourSeven_small_norm (d : ℕ) (hd : 3 ≤ d) (hr : (d+1)%6 = 3) :
    bandFourSeven.resultant (fast bandFourSeven (d+1)).2 3 3 = 6 := by
  rw [fast_geom_remainder _ bandFourSeven_monic]
  let H := bandFourSeven
  let G := geom (ZMod 7) d
  have hHd : H.natDegree ≤ G.natDegree := by rw [show H.natDegree = 3 from bandFourSeven_natDegree, geom_natDegree]; exact hd
  have hred := resultant_modByMonic_small H G bandFourSeven_monic hHd
  rw [show H.natDegree = 3 from bandFourSeven_natDegree, geom_natDegree] at hred
  change H.resultant (G %ₘ H) 3 3 = _
  rw [← hred]
  have hG : G.natDegree ≤ d := (geom_natDegree d).le
  have hmul := resultant_mul_left (X-C (3 : ZMod 7)) ((X-C (-1))^2) G d hG
  rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C] at hmul
  change H.resultant G 3 d =
    (X-C (3 : ZMod 7)).resultant G 1 d * ((X-C (-1 : ZMod 7))^2).resultant G 2 d at hmul
  rw [hmul, resultant_X_sub_C_left _ _ _ hG, resultant_X_sub_C_pow_left _ _ _ _ hG]
  have Ggeom (a : ZMod 7) : G.eval a * (a-1) = a^(d+1)-1 := by
    simpa only [G, geom, eval_finsetSum, eval_pow, eval_X] using geom_sum_mul a (d+1)
  have hsix : d+1 = 6*((d+1)/6)+3 := by omega
  have heval3 : G.eval 3 = 6 := by
    apply mul_right_cancel₀ (by decide : (3 : ZMod 7)-1 ≠ 0)
    rw [Ggeom, hsix, pow_add, pow_mul, show (3 : ZMod 7)^6=1 by decide, one_pow, one_mul]
    decide
  have hevaln : G.eval (-1) = 1 := by
    apply mul_right_cancel₀ (by decide : (-1 : ZMod 7)-1 ≠ 0)
    rw [Ggeom, hsix, pow_add, pow_mul, show (-1 : ZMod 7)^6=1 by decide, one_pow, one_mul]
    decide
  rw [heval3, hevaln, one_pow, mul_one]

theorem monicBand_seven_four : monicBand 7 4 = bandFourSeven := by
  unfold monicBand bandFourSeven
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, inv_one, map_one, pow_zero,
    mul_one, pow_one]
  have h2 : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_left (by decide)
  have h3 : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_left (by decide)
  have h4 : (4 : ZMod 7)⁻¹ = 2 := inv_eq_of_mul_eq_one_left (by decide)
  rw [h2, h3, h4]
  simp only [map_ofNat, map_neg, map_one, sub_neg_eq_add]
  have h7 : (7 : (ZMod 7)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 7 →+* (ZMod 7)[X]) 7, show (7 : ZMod 7) = 0 by decide, map_zero]
  linear_combination (1+3*X+3*X^2+X^3)*h7

end Yamamura.Research.BandResultantCompression

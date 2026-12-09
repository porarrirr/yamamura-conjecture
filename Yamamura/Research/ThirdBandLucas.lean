module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The third-band quadratic norm, as a division-free Lucas recurrence. -/

@[expose] public section

namespace Yamamura.Research.ThirdBandLucas

open Polynomial

/-- Power-sum recurrence of the roots of `T^2 + 3T + 12`. -/
def lucas (K : Type*) [Ring K] : ℕ → K
  | 0 => 2
  | 1 => -3
  | j + 2 => -3 * lucas K (j + 1) - 12 * lucas K j

theorem map_lucas {K L : Type*} [Ring K] [Ring L] (f : K →+* L) :
    ∀ j, f (lucas K j) = lucas L j
  | 0 => by simp [lucas, map_ofNat]
  | 1 => by simp [lucas, map_ofNat]
  | j + 2 => by simp [lucas, map_ofNat, map_lucas f (j+1), map_lucas f j]

theorem lucas_eq_pow_add_pow {K : Type*} [CommRing K] {u v : K}
    (hs : u + v = -3) (hp : u*v = 12) : ∀ j, lucas K j = u^j + v^j
  | 0 => by simp [lucas]; ring
  | 1 => by simpa [lucas] using hs.symm
  | j + 2 => by
    rw [lucas, lucas_eq_pow_add_pow hs hp (j+1), lucas_eq_pow_add_pow hs hp j,
      ← hs, ← hp]
    simp only [pow_succ]
    ring

/-- Geometric polynomial of degree `d`, including its constant term. -/
noncomputable def geom (K : Type*) [CommRing K] (d : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (d+1), X ^ j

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

/-- The quadratic remaining after removing the root zero in band three. -/
noncomputable def quad (K : Type*) [CommRing K] : K[X] :=
  C 2 * X^2 + C 3 * X + C 6

theorem resultant_quad_of_split {K : Type*} [Field K] (d : ℕ) {a b : K}
    (hs : 2*(a+b) = -3) (hp : a*b = 3) :
    (geom K d).resultant (quad K) d 2 =
      2^d * ((geom K d).eval a * (geom K d).eval b) := by
  let G := geom K d
  have hG : G.natDegree ≤ d := (geom_natDegree d).le
  have hfactor : quad K = C 2 * ((X - C a) * (X - C b)) := by
    unfold quad
    have hh : (C (2 : K) * (C a+C b) : K[X]) = -C 3 := by
      rw [← C_add, ← C_mul, hs, C_neg]
    have hpp : (C a * C b : K[X]) = C 3 := by rw [← C_mul, hp]
    linear_combination (norm := skip) X * hh - C 2 * hpp
    have h6 : (C 2 * C 3 : K[X]) = C 6 := by rw [← C_mul]; norm_num
    linear_combination -h6
  change G.resultant (quad K) d 2 = 2^d * (G.eval a * G.eval b)
  rw [hfactor, resultant_C_mul_right]
  have h := resultant_mul_right G (X - C a) (X - C b) d hG
  rw [natDegree_X_sub_C, natDegree_X_sub_C] at h
  change G.resultant ((X-C a)*(X-C b)) d 2 = _ at h
  rw [h, resultant_X_sub_C_right _ _ _ hG, resultant_X_sub_C_right _ _ _ hG]
  have hs' : (-1 : K)^d * (-1)^d = 1 := by rw [← mul_pow]; simp
  rw [mul_mul_mul_comm, hs', one_mul]

theorem split_norm {K : Type*} [Field K] (d : ℕ) {a b : K}
    (hs : 2*(a+b) = -3) (hp : a*b = 3) :
    11 * (geom K d).resultant (quad K) d 2 =
      2^(d+1) + 6^(d+1) - lucas K (d+1) := by
  let G := geom K d
  have hg (x : K) : G.eval x * (x-1) = x^(d+1)-1 := by
    simp only [G, geom, eval_finsetSum, eval_pow, eval_X]
    exact geom_sum_mul x (d+1)
  have hpair : 2*((a-1)*(b-1)) = 11 := by linear_combination 2*hp - hs
  have hpow : 2^(d+1) * (a^(d+1)*b^(d+1)) = (6 : K)^(d+1) := by
    rw [← mul_pow, ← mul_pow, hp]
    norm_num
  rw [lucas_eq_pow_add_pow (u:=2*a) (v:=2*b)
    (by linear_combination hs) (by linear_combination 4*hp) (d+1), mul_pow, mul_pow]
  change 11 * G.resultant (quad K) d 2 = _
  rw [resultant_quad_of_split d hs hp]
  calc
    _ = 2^(d+1) * ((G.eval a * (a-1)) * (G.eval b * (b-1))) := by
      rw [← hpair, pow_succ]
      ring
    _ = _ := by
      rw [hg, hg]
      linear_combination hpow

/-- Valid even for inseparable quadratics and in characteristic eleven.
In characteristic eleven the identity gives no cancellation; the split norm
instead directly evaluates the two roots. -/
theorem norm_identity {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) (d : ℕ) :
    11 * (geom K d).resultant (quad K) d 2 =
      2^(d+1) + 6^(d+1) - lucas K (d+1) := by
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  have h₂' : (2 : L) ≠ 0 := by
    rwa [← map_ofNat f 2, ne_eq, map_eq_zero_iff f f.injective]
  let Q : L[X] := X^2 + C (3/2) * X + C 3
  have hQ : Q.natDegree = 2 := by
    unfold Q
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans_lt (by simp)
      · simp [natDegree_C]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q (by
    have qpos : 0 < Q.natDegree := by rw [hQ]; decide
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt qpos), hQ]
    norm_num)
  change Q.eval a = 0 at ha
  simp only [Q, eval_add, eval_pow, eval_X, eval_mul, eval_C] at ha
  let b : L := -(3/2) - a
  have hs : 2*(a+b) = -3 := by
    dsimp [b]
    field_simp
    ring
  have hp : a*b = 3 := by
    dsimp [b]
    linear_combination -ha
  apply f.injective
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_lucas,
    ← resultant_map_map]
  have hm : (geom K d).map f = geom L d := by simp [geom, Polynomial.map_sum]
  have hq : (quad K).map f = quad L := by simp [quad, map_ofNat]
  rw [hm, hq]
  exact split_norm d hs hp

theorem geom_coeff_top {K : Type*} [CommRing K] (d : ℕ) : (geom K d).coeff d = 1 := by
  simp only [geom, Polynomial.finsetSum_coeff, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Dimension-padding and Frobenius transfer for any verified third-band
coefficient reduction. `N` is the declared right-hand Sylvester size. -/
theorem resultant_mod_prime {p : ℕ} [Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (d e N : ℕ) (hN : 3*p^e ≤ N) (c : ZMod p) (hc : c ≠ 0)
    (F : ℤ[X]) (hF : F.map (Int.castRingHom (ZMod p)) =
      (C c * (X * quad (ZMod p))) ^ (p^e)) :
    (((geom ℤ d).resultant F d N : ℤ) : ZMod p) =
      (-c)^d * (geom (ZMod p) d).resultant (quad (ZMod p)) d 2 := by
  let K := ZMod p
  let f := Int.castRingHom K
  let G := geom K d
  let Q := quad K
  let B : K[X] := C c * (X * Q)
  have hG : G.natDegree ≤ d := (geom_natDegree d).le
  have hqd : Q.natDegree = 2 := by
    unfold Q quad
    have ht : (C (2 : K) * X^2).natDegree = 2 := by
      rw [natDegree_C_mul h₂, natDegree_X_pow]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, ht]
    rw [ht]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans_lt (by simp)
    · simp
  have hB : B.natDegree = 3 := by
    have hQ : Q ≠ 0 := ne_zero_of_natDegree_gt (show 0 < Q.natDegree by rw [hqd]; decide)
    unfold B
    rw [natDegree_C_mul hc, natDegree_mul X_ne_zero hQ, natDegree_X, hqd]
  have hpow : (B^(p^e)).natDegree = 3*p^e := by rw [natDegree_pow, hB, Nat.mul_comm]
  have hm : (geom ℤ d).map f = G := by simp [G, geom, Polynomial.map_sum]
  have hrc : f ((geom ℤ d).resultant F d N) = G.resultant B d 3 := by
    rw [← resultant_map_map, hm, hF]
    change G.resultant (B^(p^e)) d N = _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hb0 : B ≠ 0 := ne_zero_of_natDegree_gt (show 0 < B.natDegree by rw [hB]; decide)
    rw [← hpow, resultant_add_right_deg _ _ _ _ _ le_rfl,
      show G.coeff d = 1 from geom_coeff_top d, one_pow, one_mul,
      resultant_pow_right (f:=G) (g:=B) (m:=d) (n:=p^e) hG (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb0)), hB]
    exact ZMod.pow_card_pow _
  change f ((geom ℤ d).resultant F d N) = _
  rw [hrc]
  have hel : G.resultant B d 3 = (-c)^d * G.resultant Q d 2 := by
    unfold B
    rw [resultant_C_mul_right]
    have hmul := resultant_mul_right G (X : K[X]) Q d hG
    rw [natDegree_X, hqd] at hmul
    rw [hmul]
    have hx : G.resultant X d 1 = (-1)^d := by
      have h := resultant_X_sub_C_right G d (0 : K) hG
      rw [show (X - C (0 : K) : K[X]) = X by simp] at h
      simpa [G, geom, geom_sum_succ] using h
    rw [hx, ← mul_assoc, ← mul_pow, mul_neg_one]
  exact hel

/-- The general third-band modular formula; no separability of the auxiliary quadratic
or coprimality of `p` and the degree is required. -/
theorem norm_mod_prime {p : ℕ} [Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (d e N : ℕ) (hN : 3*p^e ≤ N) (c : ZMod p) (hc : c ≠ 0)
    (F : ℤ[X]) (hF : F.map (Int.castRingHom (ZMod p)) =
      (C c * (X * quad (ZMod p))) ^ (p^e)) :
    11 * (((geom ℤ d).resultant F d N : ℤ) : ZMod p) =
      (-c)^d * (2^(d+1) + 6^(d+1) - lucas (ZMod p) (d+1)) := by
  rw [resultant_mod_prime h₂ d e N hN c hc F hF, mul_left_comm]
  exact congrArg (fun z : ZMod p => (-c)^d*z) (norm_identity h₂ d)

theorem norm_not_square {p : ℕ} [Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (h₁₁ : (11 : ZMod p) ≠ 0) (m e N : ℕ) (hN : 3*p^e ≤ N)
    (c : ZMod p) (hc : c ≠ 0)
    (F : ℤ[X]) (hF : F.map (Int.castRingHom (ZMod p)) =
      (C c * (X * quad (ZMod p))) ^ (p^e))
    (hn : ¬ IsSquare ((2^(2*m+1) + 6^(2*m+1) - lucas (ZMod p) (2*m+1)) / 11)) :
    ¬ IsSquare ((geom ℤ (2*m)).resultant F (2*m) N) := by
  let R := (geom ℤ (2*m)).resultant F (2*m) N
  let v : ZMod p := (-c)^m
  have hv : v ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hc)
  intro h
  obtain ⟨s, hs⟩ := h.map (Int.castRingHom (ZMod p))
  apply hn
  refine ⟨s/v, ?_⟩
  have hh := norm_mod_prime h₂ (2*m) e N hN c hc F hF
  change 11 * (R : ZMod p) = _ at hh
  change (R : ZMod p) = s*s at hs
  rw [hs, show (-c)^(2*m) = v^2 by dsimp [v]; rw [← pow_mul, Nat.mul_comm]] at hh
  change 11*(s*s) = v^2 * _ at hh
  apply (div_eq_iff h₁₁).mpr
  field_simp [hv]
  linear_combination -hh

theorem norm_identity_int (d : ℕ) :
    11 * (geom ℤ d).resultant (quad ℤ) d 2 = 2^(d+1) + 6^(d+1) - lucas ℤ (d+1) := by
  let f := Int.castRingHom ℚ
  apply (Int.cast_injective (α:=ℚ))
  change f _ = f _
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_lucas, ← resultant_map_map]
  have hm : (geom ℤ d).map f = geom ℚ d := by simp [geom, Polynomial.map_sum]
  have hq : (quad ℤ).map f = quad ℚ := by simp [quad, map_ofNat]
  rw [hm, hq]
  exact norm_identity (by norm_num) d

theorem lucas_eight (j : ℕ) : lucas (ZMod 8) (j+2) = 1 ∧ lucas (ZMod 8) (j+3) = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    constructor
    · exact ih.2
    · change lucas (ZMod 8) (j+4) = 1
      rw [show j+4 = (j+2)+2 by omega, lucas, ih.2, ih.1]
      decide

/-- The *auxiliary* quadratic resultant is 5 modulo 8 in every degree
`d+1 ≥ 3`. This statement alone is not about the true discriminant. -/
theorem norm_mod_eight (d : ℕ) (hd : 2 ≤ d) :
    (((geom ℤ d).resultant (quad ℤ) d 2 : ℤ) : ZMod 8) = 5 := by
  let f := Int.castRingHom (ZMod 8)
  have h := congrArg f (norm_identity_int d)
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_lucas] at h
  have hpow (r : ZMod 8) (hr : r^3=0) : r^(d+1)=0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d+1 by omega)
    rw [hk, pow_add, hr, zero_mul]
  rw [hpow 2 (by decide), hpow 6 (by decide),
    show lucas (ZMod 8) (d+1) = 1 from by
      simpa only [show d+1 = (d-1)+2 by omega] using (lucas_eight (d-1)).1] at h
  change f _ = 5
  have h' := congrArg (fun x : ZMod 8 => 3*x) h
  change 3*(11 * f _) = 3*(0+0-1) at h'
  rwa [← mul_assoc, show (3 : ZMod 8)*11=1 by decide, one_mul,
    show (3 : ZMod 8)*(0+0-1)=5 by decide] at h'

/-- A non-square certificate for the integral auxiliary quadratic norm. -/
theorem norm_int_not_square (d : ℕ) (hd : 2 ≤ d) :
    ¬ IsSquare ((geom ℤ d).resultant (quad ℤ) d 2) := by
  intro h
  have hs := h.map (Int.castRingHom (ZMod 8))
  change IsSquare ((((geom ℤ d).resultant (quad ℤ) d 2 : ℤ) : ZMod 8)) at hs
  rw [norm_mod_eight d hd] at hs
  exact (by decide : ¬ ∃ x : ZMod 8, 5 = x*x) hs

private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The exceptional denominator eleven is handled by its exact split roots 1 and 3. -/
theorem resultant_quad_eleven (d : ℕ) :
    (geom (ZMod 11) d).resultant (quad (ZMod 11)) d 2 =
      (2 : ZMod 11)^d * ((d+1 : ℕ) : ZMod 11) * (((3 : ZMod 11)^(d+1)-1) * 6) := by
  rw [resultant_quad_of_split d (a:=1) (b:=3) (by decide) (by decide)]
  have h1 : (geom (ZMod 11) d).eval 1 = ((d+1 : ℕ) : ZMod 11) := by simp [geom]
  have h3 : (geom (ZMod 11) d).eval 3 = ((3 : ZMod 11)^(d+1)-1)/(2 : ZMod 11) := by
    apply (eq_div_iff (by decide : (2 : ZMod 11) ≠ 0)).mpr
    simpa only [geom, eval_finsetSum, eval_pow, eval_X, show (3:ZMod 11)-1=2 by decide] using
      geom_sum_mul (3 : ZMod 11) (d+1)
  rw [h1, h3, div_eq_mul_inv, show (2 : ZMod 11)⁻¹ = 6 from inv_eq_of_mul_eq_one_left (by decide), mul_assoc]

/-- At thirteen the quadratic has a repeated root, so the reduced quadratic
norm is a square in every odd polynomial degree, including when it is zero. -/
theorem resultant_quad_thirteen_isSquare (m : ℕ) :
    IsSquare ((geom (ZMod 13) (2*m)).resultant (quad (ZMod 13)) (2*m) 2) := by
  rw [resultant_quad_of_split (2*m) (a:=9) (b:=9) (by decide) (by decide)]
  refine ⟨2^m * (geom (ZMod 13) (2*m)).eval 9, ?_⟩
  rw [mul_comm 2 m, pow_mul, pow_two]
  ring

private local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

private theorem pow_mod42 {a : ZMod 43} (ha : a ≠ 0) (k r : ℕ) :
    a^(42*k+r) = a^r := by
  have hp : a^42 = 1 := ZMod.pow_card_sub_one_eq_one ha
  rw [pow_add, pow_mul, hp, one_pow, one_mul]

private theorem eval_zmod43 (d : ℕ) {a y : ZMod 43} (ha : a-1 ≠ 0)
    (hy : a^(d+1)-1 = (a-1)*y) :
    (geom (ZMod 43) d).eval a = y := by
  apply mul_right_cancel₀ ha
  have h := geom_sum_mul a (d+1)
  have h' : (geom (ZMod 43) d).eval a * (a-1) = a^(d+1)-1 := by
    simpa only [geom, eval_finsetSum, eval_pow, eval_X] using h
  rw [h', hy, mul_comm]

/-- Every geometric degree congruent to 24 modulo 42 gives this same
nonzero nonsquare norm at the split prime 43. -/
theorem norm_mod43_progression (k : ℕ) :
    (geom (ZMod 43) (42*k+24)).resultant (quad (ZMod 43)) (42*k+24) 2 = 30 := by
  rw [resultant_quad_of_split (42*k+24) (a:=31) (b:=32) (by decide) (by decide),
    pow_mod42 (by decide : (2 : ZMod 43) ≠ 0)]
  have ha : (geom (ZMod 43) (42*k+24)).eval 31 = 39 := by
    apply eval_zmod43 _ (by decide)
    rw [show 42*k+24+1 = 42*k+25 by omega,
      pow_mod42 (by decide : (31 : ZMod 43) ≠ 0)]
    decide
  have hb : (geom (ZMod 43) (42*k+24)).eval 32 = 9 := by
    apply eval_zmod43 _ (by decide)
    rw [show 42*k+24+1 = 42*k+25 by omega,
      pow_mod42 (by decide : (32 : ZMod 43) ≠ 0)]
    decide
  rw [ha, hb]
  decide

/-- Split third-band norm certificates at prime 43 for degrees 79² and 81².
The much larger exponents are reduced modulo 42 before kernel computation. -/
theorem norm_6241_zmod43 :
    (geom (ZMod 43) 6240).resultant (quad (ZMod 43)) 6240 2 = 30 :=
  norm_mod43_progression 148

theorem norm_6561_zmod43 :
    (geom (ZMod 43) 6560).resultant (quad (ZMod 43)) 6560 2 = 8 := by
  rw [resultant_quad_of_split 6560 (a:=31) (b:=32) (by decide) (by decide)]
  rw [show (2 : ZMod 43)^6560 = 2^8 from pow_mod42 (by decide) 156 8]
  have ha : (geom (ZMod 43) 6560).eval 31 = 13 := by
    apply eval_zmod43 _ (by decide)
    rw [show (31 : ZMod 43)^(6560+1) = 31^9 from pow_mod42 (by decide) 156 9]
    decide
  have hb : (geom (ZMod 43) 6560).eval 32 = 3 := by
    apply eval_zmod43 _ (by decide)
    rw [show (32 : ZMod 43)^(6560+1) = 32^9 from pow_mod42 (by decide) 156 9]
    decide
  rw [ha, hb]
  decide

/-- Tail-recursive form for literal kernel-checked residue certificates. -/
def lucasCore (K : Type*) [Ring K] : ℕ → K → K → K
  | 0, a, _ => a
  | n+1, a, b => lucasCore K n b (-3*b-12*a)

theorem lucasCore_eq (K : Type*) [Ring K] (n k : ℕ) :
    lucasCore K n (lucas K k) (lucas K (k+1)) = lucas K (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h := ih (k+1)
    rw [lucasCore, show -3 * lucas K (k+1) - 12 * lucas K k = lucas K (k+2) by rfl]
    simpa only [Nat.add_assoc, Nat.add_comm n 1] using h

theorem lucas_eq_core (K : Type*) [Ring K] (n : ℕ) : lucas K n = lucasCore K n 2 (-3) := by
  simpa only [Nat.zero_add, lucas] using (lucasCore_eq K n 0).symm

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

set_option maxRecDepth 5000 in
theorem norm_81_mod5 :
    (geom (ZMod 5) 80).resultant (quad (ZMod 5)) 80 2 = 1 := by
  have h := norm_identity (K:=ZMod 5) (by decide) 80
  rw [lucas_eq_core] at h
  rwa [show (11 : ZMod 5) = 1 by decide, one_mul,
    show (2 : ZMod 5)^(80+1) + 6^(80+1) - lucasCore (ZMod 5) (80+1) 2 (-3) = 1 by decide] at h

set_option maxRecDepth 5000 in
theorem norm_81_mod23 :
    (geom (ZMod 23) 80).resultant (quad (ZMod 23)) 80 2 = 12 := by
  have h := norm_identity (K:=ZMod 23) (by decide) 80
  rw [lucas_eq_core] at h
  apply mul_left_cancel₀ (by decide : (11 : ZMod 23) ≠ 0)
  exact h.trans (by decide)

private theorem degree81_band_three_options {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hl : 3*p^e ≤ 81) (hh : 81 < 4*p^e) :
    (p = 23 ∧ e = 1) ∨ (p = 5 ∧ e = 2) := by
  have he' : e ≤ 2 := by
    by_contra hn
    have hlow : 125 ≤ p^e := calc
      125 = 5^3 := by decide
      _ ≤ p^3 := Nat.pow_le_pow_left hp5 _
      _ ≤ p^e := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases e
  · rw [pow_one] at hl hh
    have h₁ : 21 ≤ p := by omega
    have h₂ : p ≤ 27 := by omega
    interval_cases p <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime _) hp)
  · have hp' : p = 5 := by
      by_contra h
      have hg : 36 ≤ p^2 := Nat.pow_le_pow_left (by omega : 6 ≤ p) 2
      omega
    exact Or.inr ⟨hp', rfl⟩

/-- No prime-power third band at degree 81 supplies a quadratic-character
witness. The only eligible pairs are `(23,1)` and `(5,2)`, with square unit norms. -/
theorem norm_81_no_third_band_witness {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hl : 3*p^e ≤ 81) (hh : 81 < 4*p^e) :
    IsSquare ((81 : ZMod p) * (geom (ZMod p) 80).resultant (quad (ZMod p)) 80 2) := by
  rcases degree81_band_three_options hp hp5 he hl hh with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · rw [norm_81_mod23]
    decide
  · rw [norm_81_mod5]
    decide

end Yamamura.Research.ThirdBandLucas

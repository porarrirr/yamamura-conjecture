module

public import Yamamura.Research.TruncatedLogConductorProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Yamamura.Research.SecondBandCoefficients
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

/-! # Two small squareclass representatives cannot coexist

The external inputs are `Characteristic` (Granville for the pair (2,-1))
and two finite prime supplies. Neither is added as an axiom. -/

@[expose] public section
namespace Yamamura.Research.OddAtomTransfer

open Polynomial ClearedTruncatedLog

def seed (d : ℕ) := (2 ^ d + 1) / 3

/-- Granville, Theorem 1, restricted to odd indices and earlier odd indices.
Using the quotient includes the characteristic prime 3 at index 3. -/
def Characteristic : Prop :=
  ∀ d : ℕ, 2 < d → Odd d → ∃ r : ℕ, r.Prime ∧ Odd ((seed d).factorization r) ∧
    ∀ i : ℕ, 2 < i → Odd i → i < d → ¬ r ∣ seed i

noncomputable def atom (d : ℕ) := (eval (-2 : ℤ) (cyclotomic d ℤ)).toNat

noncomputable def packet (n d : ℕ) :=
  (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

private theorem atom_cast {d : ℕ} (hd : 2 < d) (K : Type*) [CommRing K] :
    (atom d : K) = eval (-2 : K) (cyclotomic d K) := by
  have he : (atom d : ℤ) = eval (-2 : ℤ) (cyclotomic d ℤ) :=
    Int.toNat_of_nonneg (cyclotomic_pos hd (-2 : ℤ)).le
  rw [← Int.cast_natCast, he]
  simpa using (eval_intCast_map (Int.castRingHom K) (cyclotomic d ℤ) (-2)).symm

private theorem atom_pos {d : ℕ} (hd : 2 < d) : 0 < atom d := by
  unfold atom
  have := cyclotomic_pos hd (-2 : ℤ)
  omega

private theorem divisor {i d : ℕ} (ho : Odd d) (hi : i ∈ d.divisors.erase 1) :
    2 < i ∧ Odd i ∧ i ≤ d := by
  have h := (Nat.mem_divisors.mp (Finset.mem_erase.mp hi).2).1
  have hodd := ho.of_dvd_nat h
  have := (Finset.mem_erase.mp hi).1
  exact ⟨by have := Nat.odd_iff.mp hodd; omega, hodd, Nat.le_of_dvd ho.pos h⟩

theorem seed_eq {d : ℕ} (ho : Odd d) :
    seed d = ∏ i ∈ d.divisors.erase 1, atom i := by
  have h := congrArg (evalRingHom (-2 : ℤ)) (prod_cyclotomic_eq_geom_sum ho.pos ℤ)
  rw [map_prod, map_sum] at h
  simp only [coe_evalRingHom, eval_pow, eval_X] at h
  have he : ((∏ i ∈ d.divisors.erase 1, atom i : ℕ) : ℤ) =
      ∑ i ∈ Finset.range d, (-2 : ℤ)^i := by
    rw [Nat.cast_prod, ← h]
    exact Finset.prod_congr rfl fun i hi => atom_cast (divisor ho hi).1 ℤ
  have hg := geom_sum_mul (-2 : ℤ) d
  rw [← he, ho.neg_pow] at hg
  have heq : 2 ^ d + 1 = (∏ i ∈ d.divisors.erase 1, atom i) * 3 := by
    have e : (2 : ℤ)^d + 1 = ((∏ i ∈ d.divisors.erase 1, atom i : ℕ) : ℤ) * 3 := by
      omega
    exact_mod_cast e
  rw [seed, heq, Nat.mul_div_cancel _ (by decide : 0 < 3)]

private theorem atom_dvd {d : ℕ} (hd : 2 < d) (ho : Odd d) : atom d ∣ seed d := by
  rw [seed_eq ho]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
    ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl d, ho.pos.ne'⟩⟩)

/-- No restriction on multiplicities in an index. The same characteristic
prime isolates the last atom in the divisor product and in the chosen set. -/
theorem independent (hg : Characteristic) {S : Finset ℕ} (hne : S.Nonempty)
    (hs : ∀ i ∈ S, 2 < i ∧ Odd i) : ¬ IsSquare (∏ i ∈ S, atom i) := by
  let d := S.max' hne
  have hd : d ∈ S := S.max'_mem hne
  obtain ⟨hd2,ho⟩ := hs d hd
  obtain ⟨p,hp,hv,he⟩ := hg d hd2 ho
  have last (U : Finset ℕ) (hu : d ∈ U) (hall : ∀ i ∈ U, 2 < i ∧ Odd i ∧ i ≤ d) :
      (∏ i ∈ U, atom i).factorization p = (atom d).factorization p := by
    rw [Nat.factorization_prod_apply (g := atom) (fun i hi => (atom_pos (hall i hi).1).ne')]
    apply Finset.sum_eq_single_of_mem d hu
    intro i hi hi'
    obtain ⟨hi2,hio,hle⟩ := hall i hi
    exact Nat.factorization_eq_zero_of_not_dvd fun h =>
      he i hi2 hio (lt_of_le_of_ne hle hi') (h.trans (atom_dvd hi2 hio))
  have hd' : d ∈ d.divisors.erase 1 := Finset.mem_erase.mpr
    ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl d, ho.pos.ne'⟩⟩
  rw [seed_eq ho, last _ hd' (fun _ => divisor ho)] at hv
  intro hsq
  have h := Nat.isSquare_iff_even_factorization.mp hsq p hp
  rw [last S hd (fun i hi => ⟨(hs i hi).1, (hs i hi).2, S.le_max' i hi⟩)] at h
  exact Nat.not_even_iff_odd.mpr hv h

variable {n p d : ℕ} [Fact p.Prime]

-- As in #926, the right degree may drop under reduction.
private theorem cast_resultant (f g : ℤ[X]) (hf : f.Monic) :
    ((f.resultant g : ℤ) : ZMod p) =
      (f.map (Int.castRingHom (ZMod p))).resultant (g.map (Int.castRingHom (ZMod p))) := by
  let t := Int.castRingHom (ZMod p)
  change t (f.resultant g) = _
  rw [← resultant_map_map, hf.natDegree_map]
  have h := resultant_add_right_deg (f.map t) (g.map t) f.natDegree
    (g.map t).natDegree (g.natDegree - (g.map t).natDegree) le_rfl
  have hc : (f.map t).coeff f.natDegree = 1 := by
    rw [coeff_map, hf.coeff_natDegree, map_one]
  rw [Nat.add_sub_of_le natDegree_map_le, hc, one_pow, one_mul] at h
  exact h

private theorem first_map (hl : p ≤ n) (hu : n < 2*p) (hp : 5 ≤ p) :
    (integralPoly n (denominator n)).map (Int.castRingHom (ZMod p)) =
      C ((denominator n / p : ℕ) : ZMod p) * X ^ p := by
  have hpr : p.Prime := Fact.out
  have hm : n < p^(1+1) := by rw [pow_two]; exact hu.trans_le (Nat.mul_le_mul_right p (by omega))
  have hd := dvd_bandLCM n p hpr.pos hl
  have hc : (denominator n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [integralPoly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  simp only [map_natCast]
  change C (denominator n : ZMod p) + (∑ i ∈ Finset.range n,
      C ((denominator n / (i+1) : ℕ) : ZMod p) * X^(i+1)) = _
  rw [hc, C_0, zero_add, Finset.sum_eq_single_of_mem (p-1) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_add_cancel hpr.one_le, map_natCast]
  · intro i hi hi'
    have hi0 := Finset.mem_range.mp hi
    have hzero : ((denominator n / (i+1) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      apply (prime_dvd_quotient_iff_not_pow_dvd hpr (by simpa using hd : p^1 ∣ bandLCM n)
        (prime_pow_not_dvd_bandLCM hpr (by decide) hm) (dvd_bandLCM n (i+1) (by omega) hi0)).mpr
      rw [pow_one]
      exact fun h => hi' (by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega); omega)
    rw [hzero, C_0, zero_mul]

private theorem scalar (k : ℕ) (hl : k*p ≤ n) (hu : n < 3*p) (hp : 5 ≤ p)
    (hk : 0 < k) : ((denominator n / (k*p) : ℕ) : ZMod p) ≠ 0 := by
  have hpr : p.Prime := Fact.out
  have hm : n < p^(1+1) := by rw [pow_two]; exact hu.trans_le (Nat.mul_le_mul_right p (by omega))
  have h := dvd_bandLCM n (k*p) (Nat.mul_pos hk hpr.pos) hl
  have hd : p^1 ∣ k*p := by rw [pow_one]; exact dvd_mul_left _ _
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hz => (prime_dvd_quotient_iff_not_pow_dvd hpr (hd.trans h)
    (prime_pow_not_dvd_bandLCM hpr (by decide) hm) h).mp hz hd

private theorem mono (hd : 2 < d) (k : ℕ) :
    (cyclotomic d (ZMod p)).resultant (X ^ k) d.totient k = 1 := by
  rw [resultant_X_pow_right _ _ _ (natDegree_cyclotomic d (ZMod p)).le,
    cyclotomic_coeff_zero _ (by omega : 1 < d)]
  rw [pow_mul, (Nat.totient_even hd).neg_one_pow, one_pow, one_mul]

private theorem first (hd : 2 < d) (hl : p ≤ n) (hu : n < 2*p) (hp : 5 ≤ p) :
    (packet n d : ZMod p) = ((denominator n / p : ℕ) : ZMod p)^d.totient := by
  have hc := scalar 1 (by simpa using hl : 1*p ≤ n) (by omega) hp (by decide)
  rw [one_mul] at hc
  rw [packet, cast_resultant _ _ (cyclotomic.monic _ _), map_cyclotomic, first_map hl hu hp,
    natDegree_C_mul hc, natDegree_X_pow, natDegree_cyclotomic, resultant_C_mul_right, mono hd,
    mul_one]

private theorem second (hd : 2 < d) (hl : 2*p ≤ n) (hu : n < 3*p) (hp : 5 ≤ p) :
    (packet n d : ZMod p) = ((denominator n / (2*p) : ℕ) : ZMod p)^d.totient * (atom d : ZMod p) := by
  let c : ZMod p := ((denominator n / (2*p) : ℕ) : ZMod p)
  let f := cyclotomic d (ZMod p)
  let B : (ZMod p)[X] := C c * (X * (X-C (-2)))
  have hc : c ≠ 0 := scalar 2 hl hu hp (by decide)
  have hpr : p.Prime := Fact.out
  have hm : n < p^(1+1) := by rw [pow_two]; exact hu.trans_le (Nat.mul_le_mul_right p (by omega))
  have hmap : (integralPoly n (denominator n)).map (Int.castRingHom (ZMod p)) = B^p := by
    simpa only [pow_one, integralPoly, denominator, bandIntegral, bandLCM, B, c] using secondBandIntegral_map (p := p) (e := 1) (by decide)
      (by simpa using hl : 2*p^1 ≤ n) (by simpa using hu : n < 3*p^1)
      (dvd_bandLCM n) (prime_pow_not_dvd_bandLCM hpr (by decide) hm)
  have hdeg : B.natDegree = 2 := by
    unfold B
    rw [natDegree_C_mul hc, natDegree_mul X_ne_zero (X_sub_C_ne_zero _),
        natDegree_X, natDegree_X_sub_C]
  have hg : f.natDegree ≤ d.totient := (natDegree_cyclotomic d (ZMod p)).le
  have hx : f.resultant X d.totient 1 = 1 := by
    have h := mono (p := p) hd 1
    rw [pow_one] at h
    exact h
  have hy : f.resultant (X - C (-2)) d.totient 1 = (atom d : ZMod p) := by
    have h := resultant_X_sub_C_pow_right f (-2) d.totient 1 hg
    rw [pow_one, pow_one, ← atom_cast hd] at h
    simpa [pow_mul, (Nat.totient_even hd).neg_one_pow] using h
  have hxy : f.resultant (X * (X - C (-2))) d.totient 2 = (atom d : ZMod p) := by
    have h := resultant_mul_right f (X : (ZMod p)[X]) (X - C (-2)) d.totient hg
    rw [natDegree_X, natDegree_X_sub_C, hx, hy, one_mul] at h
    exact h
  rw [packet, cast_resultant _ _ (cyclotomic.monic _ _), map_cyclotomic, hmap,
    resultant_pow_right _ _ _ _ le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr
      (show B ≠ 0 from fun hz => by rw [hz, natDegree_zero] at hdeg; contradiction))),
    ZMod.pow_card, natDegree_cyclotomic, hdeg, show B = C c * (X * (X-C (-2))) from rfl,
    resultant_C_mul_right, hxy]

/-- A supply of negative characters, with `avoid` specifying the integer
whose singular primes must be skipped. Only first powers of primes are used. -/
def Supply {ι : Type*} (S : Finset ι) (N : ι → ℕ) (j avoid H : ℕ) : Prop :=
  ∀ x : ℕ, x ≤ H → ¬ IsSquare x → ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
    (∀ i ∈ S, j*p ≤ N i ∧ N i < (j+1)*p) ∧ ¬p ∣ avoid ∧ ¬ IsSquare (x : ZMod p)

private theorem cancel {F : Type*} [Field F] {x y : F} (hx : x ≠ 0) (hs : IsSquare x)
    (h : IsSquare (x*y)) : IsSquare y := by
  have h' := h.mul hs.inv
  rwa [mul_comm x, mul_assoc, mul_inv_cancel₀ hx, mul_one] at h'

/-- A size bound is needed only on a representative, not the atom product.
`a` and `b` need not be squarefree. Even a product twisted by `b` is excluded. -/
theorem separate {ι : Type*} {S : Finset ι} {N D : ι → ℕ}
    (hs : ∀ i ∈ S, 2 < D i) {a b t H K : ℕ}
    (hns : ¬ IsSquare (∏ i ∈ S, atom (D i)))
    (ha : ∏ i ∈ S, atom (D i) = a * t^2) (haH : a ≤ H)
    (hb : 0 < b) (hbK : b ≤ K)
    (h₁ : Supply S N 1 1 K) (h₂ : Supply S N 2 (∏ i ∈ S, atom (D i)) H) :
    ¬ IsSquare ((b : ℤ) * ∏ i ∈ S, packet (N i) (D i)) := by
  intro h
  have hbq : IsSquare b := by
    by_contra hbn
    obtain ⟨p,hp,h5,hband,_,hneg⟩ := h₁ b hbK hbn
    let : Fact p.Prime := ⟨hp⟩
    simp only [one_mul] at hband
    have hh := h.map (Int.castRingHom (ZMod p))
    simp only [map_mul, map_prod, map_natCast, Int.coe_castRingHom] at hh
    rw [mul_comm] at hh
    apply hneg
    refine cancel ?_ ?_ hh
    · exact Finset.prod_ne_zero_iff.mpr fun i hi => by
        obtain ⟨hl,hu⟩ := hband i hi
        have hc := scalar 1 (by simpa using hl : 1*p ≤ N i) (by omega) h5 (by decide)
        rw [one_mul] at hc
        rw [first (hs i hi) hl hu h5]
        exact pow_ne_zero _ hc
    · exact Finset.isSquare_prod _ fun i hi => by
        rw [first (hs i hi) (hband i hi).1 (hband i hi).2 h5]
        exact (Nat.totient_even (hs i hi)).isSquare_pow _
  have han : ¬ IsSquare a := by
    intro hsq
    apply hns
    rw [ha]
    exact hsq.mul ⟨_, pow_two _⟩
  obtain ⟨p,hp,h5,hband,havoid,hneg⟩ := h₂ a haH han
  let : Fact p.Prime := ⟨hp⟩
  have hc (i : ι) (hi : i ∈ S) := scalar 2 (hband i hi).1 (hband i hi).2 h5 (by decide)
  have ht : (t : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hpt
    apply havoid
    rw [ha, pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpt t) a
  -- Cancel over ℚ before reducing, since the test prime can divide b.
  have hr0 : IsSquare (∏ i ∈ S, packet (N i) (D i)) := by
    apply Rat.isSquare_intCast_iff.mp
    have hh := h.map (Int.castRingHom ℚ)
    rw [map_mul, map_natCast, Int.coe_castRingHom] at hh
    exact cancel (by exact_mod_cast hb.ne' : (b : ℚ) ≠ 0) (hbq.map (Nat.castRingHom ℚ)) hh
  have hr := hr0.map (Int.castRingHom (ZMod p))
  simp only [map_prod, Int.coe_castRingHom] at hr
  have he (i : ι) (hi : i ∈ S) := second (hs i hi) (hband i hi).1 (hband i hi).2 h5
  rw [Finset.prod_congr rfl he, Finset.prod_mul_distrib, ← Nat.cast_prod, ha,
    Nat.cast_mul, Nat.cast_pow] at hr
  have htst := cancel (Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hc i hi))
    (Finset.isSquare_prod _ fun i hi => (Nat.totient_even (hs i hi)).isSquare_pow _) hr
  rw [mul_comm] at htst
  exact hneg (cancel (pow_ne_zero _ ht) ⟨_, pow_two _⟩ htst)

open TruncatedLogConductorProduct

/-- Distinct degrees may share divisors. Use the largest degree in the seed
product directly, rather than assuming its constituent atoms are disjoint. -/
theorem seed_independent (hg : Characteristic) {T : Finset ℕ} (hne : T.Nonempty)
    (hs : ∀ i ∈ T, 2 < i ∧ Odd i) : ¬ IsSquare (∏ i ∈ T, seed i) := by
  let d := T.max' hne
  have hd : d ∈ T := T.max'_mem hne
  obtain ⟨p,hp,hv,he⟩ := hg d (hs d hd).1 (hs d hd).2
  have hpos (i : ℕ) (hi : i ∈ T) : seed i ≠ 0 := by
    rw [seed_eq (hs i hi).2]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => (atom_pos (divisor (hs i hi).2 hj).1).ne'
  intro hsq
  have h := Nat.isSquare_iff_even_factorization.mp hsq p hp
  rw [Nat.factorization_prod_apply (g := seed) hpos,
    Finset.sum_eq_single_of_mem d hd (fun i hi hi' =>
      Nat.factorization_eq_zero_of_not_dvd (he i (hs i hi).1 (hs i hi).2
        (lt_of_le_of_ne (T.le_max' i hi) hi')))] at h
  exact Nat.not_even_iff_odd.mpr hv h

private theorem expand_supply {T : Finset ℕ} {j v H : ℕ} (h : Supply T id j v H) :
    Supply (T.sigma (fun i => i.divisors.erase 1)) Sigma.fst j v H := by
  intro x hx hns
  obtain ⟨p,hp,h5,hr,ha,hn⟩ := h x hx hns
  exact ⟨p,hp,h5,fun i hi => hr i.1 (Finset.mem_sigma.mp hi).1,ha,hn⟩

/-- The degree is allowed to change in every factor. The two supplies must
give common primes for all degrees, but can use different primes from each other. -/
theorem across_degrees (hg : Characteristic) {T : Finset ℕ} (hne : T.Nonempty)
    (hs : ∀ n ∈ T, 2 < n ∧ Odd n) {a b t H K : ℕ}
    (ha : ∏ n ∈ T, seed n = a * t^2) (haH : a ≤ H)
    (hb : 0 < b) (hbK : b ≤ K) (h₁ : Supply T id 1 1 K)
    (h₂ : Supply T id 2 (∏ n ∈ T, seed n) H) :
    ¬ IsSquare ((b : ℤ) * ∏ n ∈ T, conductorProduct n) := by
  let U : Finset (Σ _ : ℕ, ℕ) := T.sigma (fun i => i.divisors.erase 1)
  have hu (i : Σ _ : ℕ, ℕ) (hi : i ∈ U) : 2 < i.2 := by
    obtain ⟨hi1,hi2⟩ := Finset.mem_sigma.mp hi
    exact (divisor (hs i.1 hi1).2 hi2).1
  have he : ∏ i ∈ U, atom i.2 = ∏ n ∈ T, seed n := by
    rw [show U = T.sigma (fun i => i.divisors.erase 1) from rfl, Finset.prod_sigma]
    exact Finset.prod_congr rfl fun n hn => (seed_eq (hs n hn).2).symm
  have hns := seed_independent hg hne hs
  rw [← he] at hns h₂
  have h := separate (S := U) (N := Sigma.fst) (D := Sigma.snd) hu hns
    (he.trans ha) haH hb hbK (expand_supply h₁) (expand_supply h₂)
  unfold U at h
  rw [Finset.prod_sigma] at h
  exact h

private noncomputable def scale (n : ℕ) : ℚ :=
  (denominator n : ℚ) ^ (n - 1) * ((-1 : ℚ) ^ (n * (n - 1) / 2) * (1 / (n : ℚ)))

private theorem scale_square {m : ℕ} (hm : Odd m) : IsSquare (scale (m*m)) := by
  have he : ∃ k, m*m = 4*k+1 := by
    obtain ⟨r,hr⟩ := hm
    exact ⟨r*r+r, by rw [hr]; ring⟩
  obtain ⟨k,hk⟩ := he
  have hs : Even (m*m*(m*m-1)/2) := by
    have hmul : m*m*(m*m-1) = (m*m*k + m*m*k)*2 := by
      rw [show m*m-1 = 4*k by omega]; ring
    exact ⟨m*m*k, by omega⟩
  have hpow : Even (m*m-1) := ⟨2*k, by omega⟩
  rw [scale, hs.neg_one_pow, one_mul, one_div, Nat.cast_mul]
  exact (hpow.isSquare_pow _).mul (IsSquare.inv ⟨_, rfl⟩)

/-- A common two-band test for a product of actual discriminants. -/
theorem discriminants (hg : Characteristic) {T : Finset ℕ} (hne : T.Nonempty)
    (hs : ∀ n ∈ T, 2 < n ∧ ∃ m : ℕ, n = m*m ∧ Odd m) {a b t H K : ℕ}
    (ha : ∏ n ∈ T, seed n = a * t^2) (haH : a ≤ H)
    (hb : 0 < b) (hbK : b ≤ K) (h₁ : Supply T id 1 1 K)
    (h₂ : Supply T id 2 (∏ n ∈ T, seed n) H) :
    ¬ IsSquare ((b : ℚ) * ∏ n ∈ T, (truncatedLog n).discr) := by
  have ho (n : ℕ) (hn : n ∈ T) : 2 < n ∧ Odd n := by
    obtain ⟨h,m,rfl,hm⟩ := hs n hn
    exact ⟨h,hm.mul hm⟩
  have hc (n : ℕ) (hn : n ∈ T) : IsSquare (scale n) := by
    obtain ⟨_,m,rfl,hm⟩ := hs n hn
    exact scale_square hm
  have he (n : ℕ) (hn : n ∈ T) :
      (conductorProduct n : ℚ) = scale n * (truncatedLog n).discr := by
    rw [conductorProduct_eq_actual_discriminant (ho n hn).2.pos, scale, ← mul_assoc]
  intro hsq
  apply across_degrees hg hne ho ha haH hb hbK h₁ h₂
  apply Rat.isSquare_intCast_iff.mp
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Finset.prod_congr rfl he,
    Finset.prod_mul_distrib, mul_left_comm]
  exact (Finset.isSquare_prod _ hc).mul hsq

/-- One transition prime separates a nonempty product at the last degree
from arbitrary earlier packets, including copies of the same conductors.
No analytic or characteristic-prime hypothesis is used. -/
theorem last_degree {T S : Finset ℕ} {D : ℕ → Finset ℕ}
    (h5 : 5 ≤ p) (hl : 2*p ≤ n) (hu : n < 3*p)
    (he : ∀ i ∈ T, p ≤ i ∧ i < 2*p)
    (hd : ∀ i ∈ T, ∀ d ∈ D i, 2 < d) (hs : ∀ d ∈ S, 2 < d)
    (hneg : ¬ IsSquare (∏ d ∈ S, (atom d : ZMod p))) :
    ¬ IsSquare ((∏ i ∈ T, ∏ d ∈ D i, packet i d) * ∏ d ∈ S, packet n d) := by
  intro h
  have hh := h.map (Int.castRingHom (ZMod p))
  simp only [map_mul, map_prod, Int.coe_castRingHom] at hh
  have hunit (i : ℕ) (hi : i ∈ T) (d : ℕ) (hdi : d ∈ D i) :
      (packet i d : ZMod p) ≠ 0 ∧ IsSquare (packet i d : ZMod p) := by
    obtain ⟨hl',hu'⟩ := he i hi
    have hc := scalar 1 (by simpa using hl' : 1*p ≤ i) (by omega) h5 (by decide)
    rw [one_mul] at hc
    rw [first (hd i hi d hdi) hl' hu' h5]
    exact ⟨pow_ne_zero _ hc, (Nat.totient_even (hd i hi d hdi)).isSquare_pow _⟩
  have hr := cancel (Finset.prod_ne_zero_iff.mpr fun i hi =>
      Finset.prod_ne_zero_iff.mpr fun d hdi => (hunit i hi d hdi).1)
    (Finset.isSquare_prod _ fun i hi =>
      Finset.isSquare_prod _ fun d hdi => (hunit i hi d hdi).2) hh
  rw [Finset.prod_congr rfl (fun d hd => second (hs d hd) hl hu h5),
    Finset.prod_mul_distrib] at hr
  exact hneg (cancel (Finset.prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (scalar 2 hl hu h5 (by decide)))
    (Finset.isSquare_prod _ fun d hdi => (Nat.totient_even (hs d hdi)).isSquare_pow _) hr)

end Yamamura.Research.OddAtomTransfer

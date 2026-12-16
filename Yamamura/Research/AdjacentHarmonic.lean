module

public import Yamamura.Research.SecondBandCoefficients
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic

/-! # Adjacent harmonic truncations at a primitive contact

Both truncations use the same clearing factor. The difference of their
values at any lift of −2 has exactly one factor of the auxiliary prime.
-/

@[expose] public section
namespace Yamamura.Research.AdjacentHarmonic

open Polynomial

/-- The constant-free sum of length `j` cleared by `lcm(1,…,2p+1)`. -/
noncomputable def cleared (p j : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range j, C ((bandLCM (2*p+1)/(i+1) : ℕ) : ℤ) * X^(i+1)

private theorem not_square_dvd_lcm {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p^2 ∣ bandLCM (2*p+1) := by
  apply prime_pow_not_dvd_bandLCM hp (by decide)
  rw [pow_two]
  exact lt_of_lt_of_le (show 2*p+1 < 3*p by omega) (Nat.mul_le_mul_right p (by omega))

/-- Both choices reduce to the same scalar multiple of the p-th power. -/
theorem map_cleared {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : 2*p ≤ j) (hj' : j ≤ 2*p+1) :
    (cleared p j).map (Int.castRingHom (ZMod p)) =
      (C ((bandLCM (2*p+1)/(2*p) : ℕ) : ZMod p) * (X * (X-C (-2))))^p := by
  let : Fact p.Prime := ⟨hp⟩
  let L := bandLCM (2*p+1)
  have hL : (L : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_bandLCM _ p hp.pos (by omega))
  have hC : cleared p j = bandIntegral j L - C (L : ℤ) := by
    rw [bandIntegral, add_sub_cancel_left]
    rfl
  have hm := secondBandIntegral_map (p:=p) (e:=1) (n:=j) (L:=L) (by decide)
    (by simpa using hj) (by rw [pow_one]; omega)
    (fun k hk hkj => dvd_bandLCM _ _ hk (hkj.trans hj')) (not_square_dvd_lcm hp hp5)
  rw [hC, Polynomial.map_sub, Polynomial.map_C, hm, pow_one]
  have hc : (Int.castRingHom (ZMod p)) (L : ℤ) = 0 := by
    change ((L : ℤ) : ZMod p) = 0
    rwa [Int.cast_natCast]
  rw [hc, C_0, sub_zero]

/-- The two choices have the same zero on the residue field. -/
theorem contact {p j : ℕ} {x : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : 2*p ≤ j) (hj' : j ≤ 2*p+1) (hx : (x : ZMod p) = -2) :
    (p : ℤ) ∣ eval x (cleared p j) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) (eval x (cleared p j)) = 0
  rw [← eval₂_at_apply, ← eval_map, map_cleared hp hp5 hj hj',
    show Int.castRingHom (ZMod p) x = -2 from hx, eval_pow, eval_mul, eval_mul,
    eval_sub, eval_X, eval_C, eval_C, sub_self, mul_zero, mul_zero, zero_pow hp.ne_zero]

/-- The value modulo `p²` is independent of the choice of integer lift. -/
theorem lift_independent {p j : ℕ} {x y : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : 2*p ≤ j) (hj' : j ≤ 2*p+1) (hxy : (p : ℤ) ∣ x - y) :
    (p : ℤ)^2 ∣ eval x (cleared p j) - eval y (cleared p j) := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : (p : ℤ) ∣ eval y (derivative (cleared p j)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (eval y (derivative (cleared p j))) = 0
    rw [← eval₂_at_apply, ← eval_map, ← derivative_map, map_cleared hp hp5 hj hj',
      derivative_pow, CharP.cast_eq_zero (ZMod p) p, C_0, zero_mul, zero_mul, eval_zero]
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add (cleared p j) y (x-y)
  rw [add_comm y (x-y), sub_add_cancel] at hc
  rw [← hc, add_sub_cancel_right]
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hxy 2) c)
    (by rw [pow_two]; exact mul_dvd_mul hd hxy)

/-- At least one of the adjacent values has depth exactly one.
The choice may be made after fixing any lift modulo `p²`. -/
theorem adjacent_depth_one {p : ℕ} {x : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : (x : ZMod p) = -2) :
    ∃ j ∈ ({2*p, 2*p+1} : Finset ℕ),
      (p : ℤ) ∣ eval x (cleared p j) ∧ ¬ (p : ℤ)^2 ∣ eval x (cleared p j) := by
  have h₀ := contact hp hp5 (j:=2*p) le_rfl (by omega) hx
  have h₁ := contact hp hp5 (j:=2*p+1) (by omega) le_rfl hx
  by_cases h : (p : ℤ)^2 ∣ eval x (cleared p (2*p))
  · refine ⟨2*p+1, by simp, h₁, ?_⟩
    intro h'
    have hd := dvd_sub h' h
    rw [cleared, Finset.sum_range_succ, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      cleared, add_sub_cancel_left] at hd
    have hx0 : ¬ (p : ℤ) ∣ x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hx, neg_eq_zero]
      change ((2 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hP := Nat.prime_iff_prime_int.mp hp
    have hd' := hP.pow_dvd_of_dvd_mul_right 2 (fun hpow => hx0 (hP.dvd_of_dvd_pow hpow)) hd
    rw [← Int.natCast_pow, Int.natCast_dvd_natCast] at hd'
    apply not_square_dvd_lcm hp hp5
    have hmul := dvd_mul_of_dvd_left hd' (2*p+1)
    rwa [Nat.div_mul_cancel (dvd_bandLCM _ _ (by omega) le_rfl)] at hmul
  · exact ⟨2*p, by simp, h₀, h⟩

/-- A single truncation gives depth one simultaneously at every lift of −2. -/
theorem uniform_adjacent_depth_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ j ∈ ({2*p, 2*p+1} : Finset ℕ), ∀ x : ℤ, (x : ZMod p) = -2 →
      (p : ℤ) ∣ eval x (cleared p j) ∧ ¬ (p : ℤ)^2 ∣ eval x (cleared p j) := by
  obtain ⟨j, hj, _, h⟩ := adjacent_depth_one (x:=-2) hp hp5 (by simp)
  refine ⟨j, hj, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  have hlo : 2*p ≤ j := by omega
  have hhi : j ≤ 2*p+1 := by omega
  intro x hx
  refine ⟨contact hp hp5 hlo hhi hx, ?_⟩
  intro h'
  have hxy : (p : ℤ) ∣ -2 - x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_neg, Int.cast_ofNat, hx,
      sub_self]
  have hd := dvd_add (lift_independent hp hp5 hlo hhi hxy) h'
  exact h (by rwa [sub_add_cancel] at hd)

private theorem simple_lift {p : ℕ} (hp : p.Prime) {f : ℤ[X]} {r : ℤ}
    (h : (p : ℤ) ∣ eval r f) (h' : ¬ (p : ℤ) ∣ eval r f.derivative) :
    ∃ x : ℤ, (x : ZMod p) = (r : ZMod p) ∧ (p : ℤ)^2 ∣ eval x f := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := h
  have hb := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h'
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (n:=p)
    (-(a : ZMod p) / ((eval r f.derivative : ℤ) : ZMod p))
  have hsum : (p : ℤ) ∣ t * eval r f.derivative + a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, ht,
      div_mul_cancel₀ _ hb, neg_add_cancel]
  refine ⟨r + p*t, ?_, ?_⟩
  · rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add f r (p*t)
  obtain ⟨b, hb⟩ := hsum
  rw [← hc, ha]
  refine ⟨c*t^2+b, ?_⟩
  calc
    _ = (p : ℤ)^2*(c*t^2) + p*(t * eval r f.derivative + a) := by ring
    _ = _ := by rw [hb]; ring

private theorem linear_coprime {K : Type*} [Field K] {f : K[X]} {r : K}
    (h : eval r f ≠ 0) : IsCoprime f (X-C r) := by
  apply IsCoprime.symm
  rw [← isUnit_resultant_iff_isCoprime (monic_X_sub_C _), natDegree_X_sub_C,
    resultant_X_sub_C_left _ _ _ le_rfl, isUnit_iff_ne_zero]
  exact h

/-- Away from zero and −2 neither truncation introduces a factor of p. -/
theorem resultant_unit {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : 2*p ≤ j) (hj' : j ≤ 2*p+1) {f : ℤ[X]} (hf : f.Monic)
    (h0 : eval 0 (f.map (Int.castRingHom (ZMod p))) ≠ 0)
    (h2 : eval (-2) (f.map (Int.castRingHom (ZMod p))) ≠ 0) :
    ¬ (p : ℤ) ∣ f.resultant (cleared p j) := by
  let : Fact p.Prime := ⟨hp⟩
  let ι := Int.castRingHom (ZMod p)
  let F := f.map ι
  let G := (cleared p j).map ι
  have hF : F.Monic := hf.map ι
  have hG : G.natDegree ≤ (cleared p j).natDegree := natDegree_map_le
  have hdrop := resultant_add_right_deg F G F.natDegree G.natDegree
    ((cleared p j).natDegree - G.natDegree) le_rfl
  rw [Nat.add_sub_of_le hG, hF.coeff_natDegree, one_pow, one_mul] at hdrop
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ι (f.resultant (cleared p j)) ≠ 0
  rw [← resultant_map_map, ← hf.natDegree_map ι, hdrop, ← isUnit_iff_ne_zero,
    isUnit_resultant_iff_isCoprime hF]
  unfold G
  rw [show ι = Int.castRingHom (ZMod p) from rfl, map_cleared hp hp5 hj hj']
  apply IsCoprime.pow_right
  have hX : IsCoprime F X := by simpa using linear_coprime h0
  refine IsCoprime.mul_right ?_ (hX.mul_right (linear_coprime h2))
  let c := ((bandLCM (2*p+1)/(2*p) : ℕ) : ZMod p)
  have hc : c ≠ 0 := by
    intro ht
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp ht
    have hu := Nat.mul_dvd_mul hd (show p ∣ 2*p from dvd_mul_left _ _)
    rw [Nat.div_mul_cancel (dvd_bandLCM _ _ (by omega) (by omega)), ← pow_two] at hu
    exact not_square_dvd_lcm hp hp5 hu
  refine ⟨0, C c⁻¹, ?_⟩
  change 0 * F + C c⁻¹ * C c = 1
  rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc, C_1]

private theorem resultant_shift {p : ℕ} {x : ℤ} {f : ℤ[X]} (g : ℤ[X])
    (h : (p : ℤ)^2 ∣ eval x f) :
    (p : ℤ)^2 ∣ f.resultant g - (f - C (eval x f)).resultant g := by
  let ι := Int.castRingHom (ZMod (p^2))
  have hzero : ι (eval x f) = 0 := by
    rw [← Int.natCast_pow] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ι (f.resultant g - (f - C (eval x f)).resultant g) = 0
  rw [map_sub, ← resultant_map_map, ← resultant_map_map, Polynomial.map_sub, Polynomial.map_C,
    hzero, C_0, sub_zero, natDegree_sub_C, sub_self]

private theorem cofactor_unit {p j : ℕ} {x : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : 2*p ≤ j) (hj' : j ≤ 2*p+1) {f g : ℤ[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree)
    (h0 : eval 0 (f.map (Int.castRingHom (ZMod p))) ≠ 0)
    (hd : eval (-2) (derivative (f.map (Int.castRingHom (ZMod p)))) ≠ 0)
    (hx : (x : ZMod p) = -2) (hr : (p : ℤ)^2 ∣ eval x f)
    (hfactor : f - C (eval x f) = (X - C x)*g) :
    g.Monic ∧ ¬ (p : ℤ) ∣ g.resultant (cleared p j) := by
  have hm : (f - C (eval x f)).Monic :=
    hf.sub_of_left (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hdeg))
  rw [hfactor] at hm
  have hg := (monic_X_sub_C x).of_mul_monic_left hm
  refine ⟨hg, resultant_unit hp hp5 hj hj' hg ?_ ?_⟩
  all_goals
    let ι := Int.castRingHom (ZMod p)
    have hzer : ι (eval x f) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr)
    have hmap := congrArg (Polynomial.map ι) hfactor
    rw [Polynomial.map_sub, Polynomial.map_C, hzer, C_0, sub_zero, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show ι x = -2 from hx] at hmap
  · intro hz
    apply h0
    rw [hmap, eval_mul, hz, mul_zero]
  · rw [hmap, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd

/-- One truncation has depth one at any monic polynomial with a simple
root −2 and nonzero constant term modulo p. No splitting hypothesis
on the other roots is needed. -/
theorem resultant_depth_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ j ∈ ({2*p, 2*p+1} : Finset ℕ), ∀ f : ℤ[X], f.Monic → 0 < f.natDegree →
      eval 0 (f.map (Int.castRingHom (ZMod p))) ≠ 0 →
      eval (-2) (f.map (Int.castRingHom (ZMod p))) = 0 →
      eval (-2) (derivative (f.map (Int.castRingHom (ZMod p)))) ≠ 0 →
      (p : ℤ) ∣ f.resultant (cleared p j) ∧ ¬ (p : ℤ)^2 ∣ f.resultant (cleared p j) := by
  obtain ⟨j, hj, hu⟩ := uniform_adjacent_depth_one hp hp5
  refine ⟨j, hj, ?_⟩
  intro f hf hdeg h0 hroot hd
  let ι := Int.castRingHom (ZMod p)
  have hm : ι (-2) = -2 := by simp
  have hr : (p : ℤ) ∣ eval (-2) f := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ι (eval (-2) f) = 0
    rw [← eval₂_at_apply, ← eval_map, hm]
    exact hroot
  have hr' : ¬ (p : ℤ) ∣ eval (-2) f.derivative := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ι (eval (-2) f.derivative) ≠ 0
    rw [← eval₂_at_apply, ← eval_map, hm, ← derivative_map]
    exact hd
  obtain ⟨x, hx, hs⟩ := simple_lift hp hr hr'
  rw [Int.cast_neg, Int.cast_ofNat] at hx
  obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (p:=f) (a:=x)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  obtain ⟨hgmon, hunit⟩ := cofactor_unit hp hp5 (j:=j) (by omega) (by omega)
    hf hdeg h0 hd hx hs hg
  have hshift := resultant_shift (cleared p j) hs
  rw [hg, natDegree_mul (monic_X_sub_C _).ne_zero hgmon.ne_zero,
    resultant_mul_left _ _ _ _ le_rfl, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
    at hshift
  obtain ⟨ha, hb⟩ := hu x hx
  constructor
  · have hs' := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hshift
    have htotal := dvd_add hs' (dvd_mul_of_dvd_left ha (g.resultant (cleared p j)))
    rwa [sub_add_cancel] at htotal
  · intro hc
    have hdiff := dvd_sub hc hshift
    rw [sub_sub_cancel] at hdiff
    exact hb ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right 2 hunit hdiff)

/-- A single adjacent band separates conductor `d` from every other
conductor prime to `p`. The auxiliary prime may occur to even depth
in the original evaluation `Φ_d(-2)`. -/
theorem cyclotomic_separation {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 1 < d) (hdp : ¬ p ∣ d) (hord : IsPrimitiveRoot (-2 : ZMod p) d) :
    ∃ j ∈ ({2*p, 2*p+1} : Finset ℕ),
      (p : ℤ) ∣ (cyclotomic d ℤ).resultant (cleared p j) ∧
      ¬ (p : ℤ)^2 ∣ (cyclotomic d ℤ).resultant (cleared p j) ∧
      ∀ b : ℕ, 1 < b → ¬ p ∣ b → b ≠ d →
        ¬ (p : ℤ) ∣ (cyclotomic b ℤ).resultant (cleared p j) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (d : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hdp⟩
  have hconstant {b : ℕ} (hb : 1 < b) :
      eval 0 ((cyclotomic b ℤ).map (Int.castRingHom (ZMod p))) ≠ 0 := by
    rw [map_cyclotomic, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hb]
    exact one_ne_zero
  obtain ⟨j, hj, h⟩ := resultant_depth_one hp hp5
  have hr : eval (-2) (cyclotomic d (ZMod p)) = 0 :=
    hord.isRoot_cyclotomic (by omega)
  have hs : eval (-2) (derivative (cyclotomic d (ZMod p))) ≠ 0 := by
    rw [← eval₂_id]
    exact (separable_cyclotomic d (ZMod p)).eval₂_derivative_ne_zero
      (RingHom.id _) (by rwa [eval₂_id])
  obtain ⟨h₁, h₂⟩ := h (cyclotomic d ℤ) (cyclotomic.monic d ℤ)
    (by rw [natDegree_cyclotomic, Nat.totient_pos]; omega)
    (hconstant hd) (by rwa [map_cyclotomic]) (by rwa [map_cyclotomic])
  refine ⟨j, hj, h₁, h₂, ?_⟩
  intro b hb hbp hne
  let : NeZero (b : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hbp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  apply resultant_unit hp hp5 (by omega) (by omega) (cyclotomic.monic _ _) (hconstant hb)
  rw [map_cyclotomic, Ne, ← IsRoot.def, isRoot_cyclotomic_iff]
  exact fun hb' => hne (hb'.unique hord)

/-- A nonempty product choosing this column has a nonsquare auxiliary
resultant for a single band, regardless of the other columns selected. -/
theorem cyclotomic_product_nonsquare {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 1 < d) (hdp : ¬ p ∣ d) (hord : IsPrimitiveRoot (-2 : ZMod p) d) :
    ∃ j ∈ ({2*p, 2*p+1} : Finset ℕ),
      ∀ S : Finset ℕ, d ∈ S → (∀ b ∈ S, 1 < b ∧ ¬ p ∣ b) →
      ¬ IsSquare ((∏ b ∈ S, (cyclotomic b ℤ).resultant (cleared p j) : ℤ) : ℚ) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj, h₁, h₂, h⟩ := cyclotomic_separation hp hp5 hd hdp hord
  refine ⟨j, hj, ?_⟩
  intro S hmem hS
  let R := fun b : ℕ => (cyclotomic b ℤ).resultant (cleared p j)
  have hu : ¬ (p : ℤ) ∣ ∏ b ∈ S.erase d, R b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h b (hS b hb').1 (hS b hb').2 hne
  change ¬ IsSquare ((∏ b ∈ S, R b : ℤ) : ℚ)
  rw [Rat.isSquare_intCast_iff, ← Finset.mul_prod_erase S R hmem]
  rintro ⟨z, hz⟩
  have hP := Nat.prime_iff_prime_int.mp hp
  have hz' : (p : ℤ) ∣ z := by
    apply hP.dvd_of_dvd_pow (n:=2)
    rw [pow_two, ← hz]
    exact dvd_mul_of_dvd_left h₁ _
  apply h₂
  apply hP.pow_dvd_of_dvd_mul_right 2 hu
  change (p : ℤ)^2 ∣ R d * _
  rw [hz, ← pow_two]
  exact pow_dvd_pow_of_dvd hz' 2

end Yamamura.Research.AdjacentHarmonic

module

public import Yamamura.Research.OddSquareConductor
public import Yamamura.Research.SecondBandCoefficients
import all Yamamura.Research.OddSquareReduction
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # Exact shallow ramified valuations in the second band

Use the integer binomial factor corresponding to the unique residue root.
The proof keeps the factors from all wild lifts in the same resultant. -/

public section

namespace Yamamura.Research.RamifiedBandContact

open Polynomial
open TruncatedLogConductorProduct
open scoped BigOperators

private theorem power_lift {p : ℕ} {x y : ℤ} (h : (p : ℤ) ∣ x - y) (j : ℕ) :
    (p : ℤ)^(j+1) ∣ x^(p^j) - y^(p^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h₁ : (p : ℤ) ∣ x^(p^j) - y^(p^j) := h.trans (sub_dvd_pow_sub_pow _ _ _)
    rw [pow_succ p j, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ, mul_comm]
    exact mul_dvd_mul (dvd_geom_sum₂_self h₁) ih

private theorem coeff_factors {p L k : ℕ} (hL : L ≠ 0)
    (hk : k ∣ L) :
    (L/k).factorization p + k.factorization p = L.factorization p := by
  have hk0 : k ≠ 0 := fun h => hL (by simpa [h] using hk)
  have hq : L/k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hk)
    (Nat.pos_of_ne_zero hk0)).ne'
  rw [← Finsupp.add_apply, ← Nat.factorization_mul hq hk0, Nat.div_mul_cancel hk]

/-- The cleared harmonic value is constant modulo one more power than
the denominator, on every residue class of integers modulo p. -/
theorem eval_stable {p e n L : ℕ} (hp : p.Prime) (hL : L ≠ 0)
    (hpow : p^e ∣ L) (hden : ∀ k, 0 < k → k ≤ n → k ∣ L)
    {x y : ℤ} (hxy : (p : ℤ) ∣ x-y) :
    (p : ℤ)^(e+1) ∣ (bandIntegral n L).eval x - (bandIntegral n L).eval y := by
  simp only [bandIntegral, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.dvd_sum
  intro i hi
  let k := i+1
  have hk : k ∣ L := hden k (by dsimp [k]; omega) (Finset.mem_range.mp hi)
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have hq : L/k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hk)
    (Nat.pos_of_ne_zero hk0)).ne'
  let b := k.factorization p
  have hcoeff : p^(e-b) ∣ L/k := by
    rw [hp.pow_dvd_iff_le_factorization hq]
    have := coeff_factors (p := p) hL hk
    have := (hp.pow_dvd_iff_le_factorization hL).mp hpow
    dsimp [b]; omega
  have hstep : (p : ℤ)^(b+1) ∣ x^k-y^k := by
    obtain ⟨c,hc⟩ := (hp.pow_dvd_iff_le_factorization hk0).mpr (le_refl b)
    rw [hc, mul_comm, pow_mul, pow_mul]
    exact power_lift (hxy.trans (sub_dvd_pow_sub_pow _ _ c)) b
  have hcast : (p : ℤ)^(e-b) ∣ (L/k : ℕ) := by exact_mod_cast hcoeff
  change (p : ℤ)^(e+1) ∣ ((L/k : ℕ) : ℤ) * (x^k-y^k)
  exact (pow_dvd_pow (p : ℤ) (show e+1 ≤ (e-b)+(b+1) by omega)).trans
    (by rw [pow_add]; exact mul_dvd_mul hcast hstep)

private theorem band_shape {p e n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (he : 0 < e) (hl : 2*p^e ≤ n) (hu : n < 3*p^e) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (bandIntegral n (bandLCM n)).map (Int.castRingHom (ZMod p)) =
        (C c * (X * (X - C (-2))))^(p^e) := by
  have hp : p.Prime := Fact.out
  have hpos := Nat.pow_pos hp.pos (n := e)
  have hmax : ¬ p^(e+1) ∣ bandLCM n := by
    apply prime_pow_not_dvd_bandLCM hp (by omega)
    rw [pow_succ]
    exact hu.trans_le (by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨_, ?_, secondBandIntegral_map he hl hu (dvd_bandLCM _) hmax⟩
  intro h
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
  exact (prime_dvd_quotient_iff_not_pow_dvd hp
    (dvd_bandLCM n _ hpos (by omega)) hmax
    (dvd_bandLCM n _ (by omega) hl)).mp hdiv ⟨2, mul_comm _ _⟩

private theorem binomial_remainder {p a t n L : ℕ} (hp : p.Prime) (hL : L ≠ 0)
    (hpow : p^(a+t) ∣ L) (hden : ∀ k, 0 < k → k ≤ n → k ∣ L) (u : ℤ) :
    let s := p^a
    let T := (X^s-C (u^s) : ℤ[X])
    let A := bandIntegral n L
    (A %ₘ T).map (Int.castRingHom (ZMod (p^(t+1)))) =
      C ((A.eval u : ℤ) : ZMod (p^(t+1))) := by
  let s := p^a
  let : Fact (1 < p^(t+1)) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  let K := ZMod (p^(t+1))
  let f := Int.castRingHom K
  let T := (X^s - C (u^s) : ℤ[X])
  let A := bandIntegral n L
  have hs : s ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hm : T.Monic := monic_X_pow_sub_C _ hs
  have hTm : T.map f = (X^s - C (f u ^s) : K[X]) := by simp [T]
  change (A %ₘ T).map f = C (f (A.eval u))
  rw [map_modByMonic f hm]
  have hlt : (C (f (A.eval u))).degree < (T.map f).degree := by
    rw [hTm, degree_X_pow_sub_C (Nat.pos_of_ne_zero hs)]
    exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hs))
  calc
    _ = (C (f (A.eval u))) %ₘ (T.map f) := ?_
    _ = _ := (modByMonic_eq_self_iff (hm.map f)).mpr hlt
  apply modByMonic_eq_of_dvd_sub (hm.map f)
  rw [hTm]
  simp only [A, bandIntegral, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, eval_add, eval_C, eval_finsetSum,
    eval_mul, eval_pow, eval_X, map_add, map_sum, map_mul, map_pow, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.dvd_sum
  intro i hi
  let k := i+1
  have hk : k ∣ L := hden k (by dsimp [k]; omega) (Finset.mem_range.mp hi)
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  by_cases hsdiv : s ∣ k
  · obtain ⟨b,hb⟩ := hsdiv
    change X^s-C (f u)^s ∣ C (f ((L/k : ℕ) : ℤ)) * (X^k-C (f u)^k)
    rw [hb, pow_mul, pow_mul]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ b) _
  · have hq : L/k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hk)
      (Nat.pos_of_ne_zero hk0)).ne'
    have hc : p^(t+1) ∣ L/k := by
      rw [hp.pow_dvd_iff_le_factorization hq]
      have := coeff_factors (p := p) hL hk
      have := (hp.pow_dvd_iff_le_factorization hL).mp hpow
      have hlt' : k.factorization p < a := Nat.lt_of_not_ge
        (fun h => hsdiv ((hp.pow_dvd_iff_le_factorization hk0).mpr h))
      omega
    have hz : f ((L/k : ℕ) : ℤ) = 0 := by
      exact (map_natCast f (L/k)).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hc)
    change X^s-C (f u)^s ∣ C (f ((L/k : ℕ) : ℤ)) * (X^k-C (f u)^k)
    rw [hz, C_0, zero_mul]; exact dvd_zero _


/-- A constant residue of the remainder through precision t+1 gives
exactly t times the monic factor's degree in its resultant. -/
private theorem binomial_norm {p t n : ℕ} [Fact p.Prime]
    {T A : ℤ[X]} (hm : T.Monic) (hTn : T.natDegree ≤ n) (hAn : A.natDegree ≤ n)
    {v : ℤ} (hv : (p : ℤ)^t ∣ v) (hv' : ¬ (p : ℤ)^(t+1) ∣ v)
    (hrem : (A %ₘ T).map (Int.castRingHom (ZMod (p^(t+1)))) =
      C (v : ZMod (p^(t+1)))) :
    ∃ b : ℤ, ¬ (p : ℤ) ∣ b ∧ T.resultant A T.natDegree n = (p : ℤ)^(t*T.natDegree)*b := by
  let R := A %ₘ T
  let f := Int.castRingHom (ZMod p)
  let g := Int.castRingHom (ZMod (p^(t+1)))
  have hdiff : (R-C v).map g = 0 := by
    rw [Polynomial.map_sub, map_C, hrem]
    exact sub_self _
  have hpoly : C ((p : ℤ)^(t+1)) ∣ R-C v := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change g ((R-C v).coeff i) = 0
    rw [← coeff_map, hdiff, coeff_zero]
  obtain ⟨D,hD⟩ := hpoly
  obtain ⟨c,hc⟩ := hv
  have hcu : ¬ (p : ℤ) ∣ c := by
    intro hd
    exact hv' (by rw [hc, pow_succ]; exact mul_dvd_mul_left _ hd)
  let U := C c + C (p : ℤ)*D
  have hu : U.map f = C (f c) := by
    simp [U, f]
  have heq : R = C ((p : ℤ)^t)*U := by
    dsimp only [U]
    rw [sub_eq_iff_eq_add.mp hD, hc, pow_succ]
    simp only [C_mul]
    ring
  have hr : T.resultant A T.natDegree n = T.resultant R T.natDegree n := by
    calc
      _ = T.resultant (R+T*(A /ₘ T)) T.natDegree n :=
        congrArg (fun B : ℤ[X] => T.resultant B T.natDegree n) (A.modByMonic_add_div T).symm
      _ = _ := resultant_add_mul_right _ _ _ _ _
        (by rw [natDegree_divByMonic A hm]; omega) le_rfl
  refine ⟨T.resultant U T.natDegree n, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f _ ≠ 0
    rw [← resultant_map_map, hu, resultant_C_right, ← hm.natDegree_map f,
      (hm.map f).coeff_natDegree, one_pow, one_mul]
    exact pow_ne_zero _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hcu)
  · rw [hr, heq, resultant_C_mul_right, pow_mul]

private theorem coprime_linear {K : Type*} [Field K] {Q : K[X]} {x : K}
    (h : Q.eval x ≠ 0) : IsCoprime Q (X-C x) := by
  obtain ⟨D,hD⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (Q-C (Q.eval x)) x by simp [IsRoot])
  refine ⟨C (Q.eval x)⁻¹, -C (Q.eval x)⁻¹*D, ?_⟩
  calc
    _ = C (Q.eval x)⁻¹ * (Q-(X-C x)*D) := by ring
    _ = 1 := by rw [← hD, sub_sub_cancel, ← C_mul, inv_mul_cancel₀ h, C_1]

private theorem norm_unit {p n : ℕ} [Fact p.Prime] {Q A : ℤ[X]}
    (hQ : Q.Monic) (hA : A.natDegree ≤ n)
    (hc : IsCoprime (Q.map (Int.castRingHom (ZMod p))) (A.map (Int.castRingHom (ZMod p)))) :
    ¬ (p : ℤ) ∣ Q.resultant A Q.natDegree n := by
  let f := Int.castRingHom (ZMod p)
  have ha : (A.map f).natDegree ≤ n := natDegree_map_le.trans hA
  have h := resultant_add_right_deg (Q.map f) (A.map f) Q.natDegree
    (A.map f).natDegree (n-(A.map f).natDegree) le_rfl
  have ht : (Q.map f).coeff Q.natDegree = 1 := by
    rw [← hQ.natDegree_map f, (hQ.map f).coeff_natDegree]
  rw [Nat.add_sub_of_le ha, ht, one_pow, one_mul] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f _ ≠ 0
  rw [← resultant_map_map, h, ← hQ.natDegree_map f]
  exact resultant_ne_zero _ _ hc


private theorem power_exact {p j : ℕ} {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) (hp : p ≠ 0) :
    (p : ℤ)^j ∣ (p : ℤ)^j*z ∧ ¬ (p : ℤ)^(j+1) ∣ (p : ℤ)^j*z := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp))]
  exact hz

private theorem transfer_exact {p j : ℕ} {x y : ℤ}
    (h : (p : ℤ)^(j+1) ∣ x-y)
    (hy : (p : ℤ)^j ∣ y ∧ ¬ (p : ℤ)^(j+1) ∣ y) :
    (p : ℤ)^j ∣ x ∧ ¬ (p : ℤ)^(j+1) ∣ x :=
  ⟨(dvd_sub_left hy.1).mp ((pow_dvd_pow _ (Nat.le_succ _)).trans h),
   fun hx => hy.2 ((dvd_sub_right hx).mp h)⟩

private theorem int_factorization {p j : ℕ} (hp : p.Prime) {v : ℤ}
    (h : (p : ℤ)^j ∣ v ∧ ¬ (p : ℤ)^(j+1) ∣ v) : v.natAbs.factorization p = j := by
  have hv : v.natAbs ≠ 0 := by
    intro hv0
    exact h.2 (by rw [Int.natAbs_eq_zero.mp hv0]; exact dvd_zero _)
  have powers (i : ℕ) : (p : ℤ)^i ∣ v ↔ i ≤ v.natAbs.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hv, ← Int.natCast_dvd_natCast, Nat.cast_pow,
      Int.dvd_natAbs]
  have hh := (powers j).mp h.1
  have hh' := mt (powers (j+1)).mpr h.2
  omega

private theorem full_norm {n : ℕ} (hn : 0 < n) (A : ℤ[X]) (hA : A.natDegree ≤ n)
    (ha : A = ClearedTruncatedLog.integralPoly n (ClearedTruncatedLog.denominator n)) :
    (X^n-1 : ℤ[X]).resultant A n n = A.eval 1 * conductorProduct n := by
  let S : ℤ[X] := ∑ i ∈ Finset.range n, X^i
  have hS : S.Monic := monic_geom_sum_X (by omega)
  have hsum : (X-C (1 : ℤ))*S = (X^n-1 : ℤ[X]) := by
    rw [C_1, mul_comm]
    exact geom_sum_mul X n
  have hdeg : n = (X-C (1 : ℤ)).natDegree+S.natDegree := by
    rw [← (monic_X_sub_C _).natDegree_mul hS, hsum]
    simpa only [C_1] using (natDegree_X_pow_sub_C (n := n) (1 : ℤ)).symm
  have hprod : S.resultant A S.natDegree n = conductorProduct n := by
    let I := n.divisors.erase 1
    have hSI : (∏ d ∈ I, cyclotomic d ℤ) = S := prod_cyclotomic_eq_geom_sum hn ℤ
    have h := resultant_prod_left I (fun d => cyclotomic d ℤ) A n
      (by simp [(cyclotomic.monic _ ℤ).leadingCoeff]) hA
    rw [hSI] at h
    rw [h, conductorProduct]
    apply Finset.prod_congr rfl
    intro d _
    let Q := cyclotomic d ℤ
    change Q.resultant A Q.natDegree n = _
    have hpad := resultant_add_right_deg Q A Q.natDegree A.natDegree (n-A.natDegree) le_rfl
    rw [Nat.add_sub_of_le hA, (cyclotomic.monic d ℤ).coeff_natDegree, one_pow, one_mul] at hpad
    rw [hpad, ha]
  have h := resultant_mul_left (X-C (1 : ℤ)) S A n hA
  rwa [hsum, ← hdeg, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hA, hprod] at h

/-- Let s be the exact p-power dividing n. At the unique second-band zero,
a depth t ≤ e − vₚ(n) of the *integer value at −2* gives depth s*t
in the complete conductor product. This includes ramified degrees. -/
theorem exact_depth {p a e t r n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hl : 2*p^e ≤ n) (hu : n < 3*p^e) (hn : n = p^a*r) (hrp : ¬ p ∣ r)
    (ht : 0 < t) (hsh : a+t ≤ e) (hz : (-2 : ZMod p)^n = 1)
    (hv : (p : ℤ)^t ∣ (bandIntegral n (bandLCM n)).eval (-2))
    (hnv : ¬ (p : ℤ)^(t+1) ∣ (bandIntegral n (bandLCM n)).eval (-2)) :
    (conductorProduct n).natAbs.factorization p = t*p^a := by
  let s := p^a
  let j := t*s
  let z : ℤ := -2
  let u := z^(p^j)
  let w := u^s
  let L := bandLCM n
  let A := bandIntegral n L
  let T : ℤ[X] := X^s-C w
  let Q : ℤ[X] := ∑ i ∈ Finset.range r, (X^s)^i*(C w)^(r-1-i)
  let F : ℤ[X] := X^n-1
  let G : ℤ[X] := X^n-C (w^r)
  let f := Int.castRingHom (ZMod p)
  let g := Int.castRingHom (ZMod (p^(j+1)))
  have hp : p.Prime := Fact.out
  have hsn : 0 < s := pow_pos hp.pos _
  have hepow : 0 < p^e := pow_pos hp.pos _
  have hn0 : 0 < n := by omega
  have hr0 : 0 < r := by by_contra! h; rw [show r = 0 by omega, mul_zero] at hn; omega
  have hL : L ≠ 0 := ClearedTruncatedLog.denominator_ne_zero n
  have hpe : p^e ∣ L := dvd_bandLCM n _ hepow (by omega)
  have hfu : f u = -2 := by simp [f, u, z, ZMod.pow_card_pow]
  have hfw : f w = -2 := by rw [show f w = f u ^ (p^a) from map_pow f _ _, hfu, ZMod.pow_card_pow]
  have hres : f u = f z := by simpa [z, f] using hfu
  have huz : (p : ℤ) ∣ u-z := (ZMod.intCast_eq_intCast_iff_dvd_sub z u p).mp hres.symm
  have heval : (p : ℤ)^(t+1) ∣ A.eval u-A.eval z :=
    (pow_dvd_pow _ (show t+1 ≤ e+1 by omega)).trans
      (eval_stable hp hL hpe (dvd_bandLCM n) huz)
  have hdepth := transfer_exact heval ⟨hv, hnv⟩
  have hT : T.Monic := monic_X_pow_sub_C _ hsn.ne'
  have hTs : T.natDegree = s := natDegree_X_pow_sub_C w
  have hG : G.Monic := monic_X_pow_sub_C _ hn0.ne'
  have hprod : T*Q = G := by
    dsimp only [T, Q, G]
    rw [mul_comm, geom_sum₂_mul, ← pow_mul, ← map_pow, ← hn]
  have hQ : Q.Monic := hT.of_mul_monic_left (hprod ▸ hG)
  have hgdeg : T.natDegree + Q.natDegree = n := by
    rw [← hT.natDegree_mul hQ, hprod]
    exact natDegree_X_pow_sub_C _
  have hAn : A.natDegree ≤ n := by
    unfold A bandIntegral
    apply natDegree_add_le_of_degree_le (by simp)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Finset.mem_range.mp hi)
  have hpn : p^(a+t) ∣ L := (pow_dvd_pow p hsh).trans hpe
  obtain ⟨b,hbu,hb⟩ := binomial_norm hT (by omega : T.natDegree ≤ n) hAn hdepth.1 hdepth.2
    (binomial_remainder hp hL hpn (dvd_bandLCM n) u)
  rw [hTs] at hb
  have hz0 : (f z) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0
      exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa [f,z] using h2
  have hQ0 : (Q.map f).eval 0 ≠ 0 := by
    intro h0
    have h := congrArg (fun P : ℤ[X] => (P.map f).eval 0) hprod
    simp only [Polynomial.map_mul, eval_mul, h0, mul_zero, G, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_pow, eval_X,
      eval_C, zero_pow hn0.ne', zero_sub, map_pow] at h
    have hw0 : f w ≠ 0 := by simpa only [hfw, f, z, Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat] using hz0
    exact (neg_ne_zero.mpr (pow_ne_zero r hw0)) h.symm
  have hQz : (Q.map f).eval (f z) ≠ 0 := by
    have hsval : (f z)^s = f w := by
      simp [s, ZMod.pow_card_pow, hfw, f, z]
    simp only [Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, hsval, geom_sum₂_self]
    exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff r p).mp hrp)
      (pow_ne_zero _ (by simpa [w, map_pow, hres] using (pow_ne_zero s hz0 : (f z)^s ≠ 0)))
  obtain ⟨c,hc,hform⟩ := band_shape hp5 (by omega) hl hu
  have htail : ¬ (p : ℤ) ∣ Q.resultant A Q.natDegree n := by
    apply norm_unit hQ hAn
    rw [show A.map f = _ from hform]
    apply IsCoprime.pow_right
    apply IsCoprime.mul_right
    · exact ⟨0,C c⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc, C_1]⟩
    apply IsCoprime.mul_right (by simpa using coprime_linear hQ0)
    exact coprime_linear (by simpa [z,f] using hQz)
  have hgexact : (p : ℤ)^j ∣ G.resultant A n n ∧ ¬ (p : ℤ)^(j+1) ∣ G.resultant A n n := by
    have h := resultant_mul_left T Q A n hAn
    rw [hprod, hgdeg, hTs, hb, mul_assoc] at h
    rw [h]
    exact power_exact (fun hd =>
      ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).elim hbu htail) hp.ne_zero
  have hwr : (p : ℤ)^(j+1) ∣ w^r-1 := by
    have hzn : (p : ℤ) ∣ z^n-1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one]
      simpa only [z, Int.cast_neg, Int.cast_ofNat, sub_eq_zero] using hz
    have h := power_lift hzn j
    rw [one_pow] at h
    convert h using 1
    simp only [w,u,s, hn, ← pow_mul, mul_assoc, mul_comm]
  have hcong : (p : ℤ)^(j+1) ∣ F.resultant A n n-G.resultant A n n := by
    have hw : g (w^r) = 1 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (w^r-1) (p^(j+1))).mpr (by simpa using hwr)
      exact sub_eq_zero.mp (by simpa [g] using h)
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change g (F.resultant A n n-G.resultant A n n) = 0
    rw [map_sub, ← resultant_map_map, ← resultant_map_map]
    have heq : F.map g = G.map g := by simp only [F,G,Polynomial.map_sub, Polynomial.map_one, Polynomial.map_C, hw, C_1]
    rw [heq, sub_self]
  have hFx := int_factorization hp (transfer_exact hcong hgexact)
  have hfull : F.resultant A n n = A.eval 1 * conductorProduct n := full_norm hn0 A hAn rfl
  have hthree : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h1 : ¬ (p : ℤ) ∣ A.eval 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (A.eval 1) ≠ 0
    rw [← eval_map_apply, show A.map f = _ from hform]
    simp only [map_one, eval_pow, eval_mul, eval_sub, eval_X, eval_C, one_mul,
      show (1 : ZMod p)-(-2) = 3 by ring]
    exact pow_ne_zero _ (mul_ne_zero hc hthree)
  have hR := transfer_exact hcong hgexact
  rw [hfull] at hFx hR
  have hne : A.eval 1 * conductorProduct n ≠ 0 := fun h => hR.2 (h ▸ dvd_zero _)
  have hu₁ : ¬ p ∣ (A.eval 1).natAbs := by
    rwa [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  rw [Int.natAbs_mul, Nat.factorization_mul
    (Int.natAbs_ne_zero.mpr (left_ne_zero_of_mul hne))
    (Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul hne)), Finsupp.add_apply,
    (Nat.factorization_eq_zero_iff _ _).mpr (Or.inr (Or.inl hu₁)), zero_add] at hFx
  exact hFx


/-- In odd-square degrees the power of p multiplying the contact depth
is odd, so every covered odd depth forces the symmetric Galois group. -/
theorem symmetric_of_odd_depth {m p e t : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hm : 3 ≤ m) (ho : Odd m) (hl : 2*p^e ≤ m^2) (hu : m^2 < 3*p^e)
    (ht : Odd t) (hsh : (m^2).factorization p+t ≤ e)
    (hz : (-2 : ZMod p)^(m^2) = 1)
    (hv : (p : ℤ)^t ∣ (bandIntegral (m^2) (bandLCM (m^2))).eval (-2))
    (hnv : ¬ (p : ℤ)^(t+1) ∣ (bandIntegral (m^2) (bandLCM (m^2))).eval (-2)) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  have hp : p.Prime := Fact.out
  have h := exact_depth hp5 hl hu (Nat.ordProj_mul_ordCompl_eq_self (m^2) p).symm
    (Nat.not_dvd_ordCompl hp (pow_ne_zero _ (by omega : m ≠ 0)))
    (by obtain ⟨k,hk⟩ := ht; omega) hsh hz hv hnv
  apply (OddSquare.galois_iff hm).mpr
  apply discr_not_isSquare_of_odd_conductorProduct (pow_two m) ho
  rw [h]
  exact ht.mul (hp.odd_of_ne_two (by omega)).pow

/-- The first nonzero divided digit suffices even at a prime dividing
the prescribed square root. The band and oddness force enough room for it. -/
theorem symmetric_of_first_digit {m p e : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hm : 3 ≤ m) (ho : Odd m) (hl : 2*p^e ≤ m^2) (hu : m^2 < 3*p^e)
    (hz : (-2 : ZMod p)^(m^2) = 1)
    (hd : ¬ (p : ℤ)^2 ∣ (bandIntegral (m^2) (bandLCM (m^2))).eval (-2)) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  have hp : p.Prime := Fact.out
  have hpow : 0 < p^e := pow_pos hp.pos _
  have hsmall : (m^2).factorization p < e := by
    by_contra! ha
    obtain ⟨b,hb⟩ := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (by omega : m ≠ 0))).mpr ha
    rw [hb, mul_comm 2] at hl
    rw [hb, mul_comm 3] at hu
    have hb2 := Nat.le_of_mul_le_mul_left hl hpow
    have hb3 := Nat.lt_of_mul_lt_mul_left hu
    rw [show b = 2 by omega, mul_comm] at hb
    exact (ho.pow (n := 2)).not_two_dvd_nat ⟨_, hb⟩
  obtain ⟨c,_,hform⟩ := band_shape hp5 (by omega) hl hu
  apply symmetric_of_odd_depth (t := 1) hp5 hm ho hl hu odd_one (by omega) hz _ hd
  rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let f := Int.castRingHom (ZMod p)
  change f ((bandIntegral _ _).eval (-2)) = 0
  rw [← eval_map_apply, hform]
  simp [f, hp.ne_zero]

private theorem sum_multiples {R : Type*} [AddCommMonoid R] {s r : ℕ} (hs : 0 < s)
    (f : ℕ → R) :
    ∑ i ∈ (Finset.range (s*r)).filter (fun i => s ∣ i+1), f (i+1) =
      ∑ j ∈ Finset.range r, f (s*(j+1)) := by
  symm
  apply Finset.sum_bij (fun j _ => s*(j+1)-1)
  · intro j hj
    have hpos : 0 < s*(j+1) := Nat.mul_pos hs (Nat.succ_pos j)
    have hle : s*(j+1) ≤ s*r := Nat.mul_le_mul_left s (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by rw [Nat.sub_add_cancel (by omega : 1 ≤ s*(j+1))]; exact dvd_mul_right _ _⟩
  · intro i _ j _ hij
    have hi : 0 < s*(i+1) := Nat.mul_pos hs (Nat.succ_pos i)
    have hj : 0 < s*(j+1) := Nat.mul_pos hs (Nat.succ_pos j)
    change s*(i+1)-1 = s*(j+1)-1 at hij
    have h := Nat.eq_of_mul_eq_mul_left hs (show s*(i+1) = s*(j+1) by omega)
    omega
  · intro i hi
    obtain ⟨hbound,⟨b,hb⟩⟩ := Finset.mem_filter.mp hi
    have hpos : 0 < b := by by_contra! h; rw [show b = 0 by omega, mul_zero] at hb; omega
    have hle : b ≤ r := Nat.le_of_mul_le_mul_left (hb ▸ (Finset.mem_range.mp hbound)) hs
    refine ⟨b-1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b), ← hb]; omega
  · intro j _
    have hpos : 0 < s*(j+1) := Nat.mul_pos hs (Nat.succ_pos j)
    change f (s*(j+1)) = f (s*(j+1)-1+1)
    rw [Nat.sub_add_cancel hpos]

private theorem inflated_denominator {p a e r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 2*p^e ≤ r) (hu : r < 3*p^e) :
    ∃ U : ℕ, ¬ p ∣ U ∧ bandLCM (p^a*r) = p^a*bandLCM r*U := by
  let s := p^a
  let n := s*r
  have hs : 0 < s := Nat.pow_pos hp.pos
  have hr := Nat.pow_pos hp.pos (n := e)
  have hsn : s ≤ n := by
    calc s = s*1 := (mul_one s).symm
         _ ≤ n := Nat.mul_le_mul_left _ (by omega)
  have hSL : s ∣ bandLCM n := dvd_bandLCM n _ hs hsn
  have hD : bandLCM r ∣ bandLCM n/s := by
    apply Finset.lcm_dvd
    intro i hi
    rw [Nat.dvd_div_iff_mul_dvd hSL]
    exact dvd_bandLCM n _ (Nat.mul_pos hs (Nat.succ_pos i))
      (Nat.mul_le_mul_left s (Finset.mem_range.mp hi))
  obtain ⟨U,hU⟩ := (Nat.dvd_div_iff_mul_dvd hSL).mp hD
  refine ⟨U, ?_, hU⟩
  rintro ⟨v,hv⟩
  have hmax : ¬ p^(a+e+1) ∣ bandLCM n := by
    apply prime_pow_not_dvd_bandLCM hp (by omega)
    have hrr : r < p^e*p := hu.trans_le (by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega))
    rw [pow_succ, pow_add, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hrr hs
  obtain ⟨b,hb⟩ := dvd_bandLCM r (p^e) hr (by omega)
  apply hmax
  refine ⟨b*v, ?_⟩
  rw [hU, hb, hv, pow_succ, pow_add]
  dsimp only [s]; ring

private theorem inflated_value {p a e r U : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hl : 2*p^e ≤ r)
    (hL : bandLCM (p^a*r) = p^a*bandLCM r*U) (z : ℤ) :
    (p : ℤ)^(e+1) ∣ (bandIntegral (p^a*r) (bandLCM (p^a*r))).eval z -
      (U : ℤ)*((bandIntegral r (bandLCM r)).eval z - bandLCM r) := by
  let s := p^a
  let S := bandLCM r
  let L := bandLCM (s*r)
  let f := Int.castRingHom (ZMod (p^(e+1)))
  have hp : p.Prime := Fact.out
  have hs : 0 < s := pow_pos hp.pos _
  have hr := pow_pos hp.pos e
  have heS : p^e ∣ S := dvd_bandLCM r _ hr (by omega)
  have heL : p^(a+e) ∣ L := by
    obtain ⟨b,hb⟩ := heS
    refine ⟨b*U, ?_⟩
    change bandLCM (p^a*r) = _
    rw [hL, pow_add]
    change p^a*S*U = _; rw [hb]; ring
  have hzero : f (L : ℤ) = 0 := by
    exact (map_natCast f L).trans ((ZMod.natCast_eq_zero_iff _ _).mpr
      ((pow_dvd_pow p (by omega : e+1 ≤ a+e)).trans heL))
  let coeff (k : ℕ) := f ((L/k : ℕ) : ℤ) * (f z)^k
  have hstable := eval_stable (L := S) hp (ClearedTruncatedLog.denominator_ne_zero r) heS (dvd_bandLCM r)
    (x := z^s) (y := z) (by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      exact sub_eq_zero.mpr (ZMod.pow_card_pow _))
  have hsel :
      ∑ i ∈ Finset.range (s*r), coeff (i+1) = ∑ k ∈ Finset.range r, coeff (s*(k+1)) := by
    rw [← sum_multiples hs coeff]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hoff
    have hsnot : ¬ s ∣ i+1 := fun h => hoff (Finset.mem_filter.mpr ⟨hi,h⟩)
    have hq : i+1 ∣ L := dvd_bandLCM (s*r) _ (by omega) (Finset.mem_range.mp hi)
    have hL0 : L ≠ 0 := ClearedTruncatedLog.denominator_ne_zero _
    have hc := coeff_factors (p := p) hL0 hq
    have hbound := (hp.pow_dvd_iff_le_factorization hL0).mp heL
    have hilt : (i+1).factorization p < a := Nat.lt_of_not_ge
      (fun h => hsnot ((hp.pow_dvd_iff_le_factorization (by omega : i+1 ≠ 0)).mpr h))
    have hq0 : L/(i+1) ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hq)
      (Nat.succ_pos i)).ne'
    have hdiv : p^(e+1) ∣ L/(i+1) := (hp.pow_dvd_iff_le_factorization hq0).mpr (by omega)
    have hz := (map_natCast f (L/(i+1))).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hdiv)
    simp only [coeff, hz, zero_mul]
  have hcoef (k : ℕ) (hk : 0 < k) (hkr : k ≤ r) :
      L/(s*k) = U*(S/k) := by
    have h := Nat.mul_div_cancel' (dvd_bandLCM r k hk hkr)
    have hprod : L = (s*k)*(U*(S/k)) := by
      change bandLCM (p^a*r) = _
      rw [hL]; change s*S*U = _
      calc s*S*U = s*(k*(S/k))*U := by rw [h]
           _ = _ := by ring
    rw [hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos hs hk)]
  have heq : f ((bandIntegral (s*r) L).eval z) =
      f ((U : ℤ)*((bandIntegral r S).eval (z^s)-S)) := by
    simp only [bandIntegral, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
      add_sub_cancel_left, map_add, map_mul, map_sum, map_pow, hzero, zero_add, Finset.mul_sum]
    change (∑ i ∈ Finset.range (s*r), coeff (i+1)) = _
    rw [hsel]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [coeff, hcoef (i+1) (Nat.succ_pos _) (Finset.mem_range.mp hi), Nat.cast_mul,
      map_mul, pow_mul, mul_assoc]
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f ((bandIntegral (s*r) L).eval z - (U : ℤ)*((bandIntegral r S).eval z-S)) = 0
  rw [map_sub, heq, sub_eq_zero, map_mul, map_mul, map_sub, map_sub]
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^(e+1))).mpr (by simpa using hstable)
  have hv : f ((bandIntegral r S).eval (z^s)) = f ((bandIntegral r S).eval z) := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub, f, Int.coe_castRingHom] using h
  rw [hv]

/-- In positive ramification height, a single tame seed with its constant
term removed supplies the exact shallow valuation at *every* height. -/
theorem tower_depth {p a e t r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (ha : 0 < a) (hl : 2*p^e ≤ r) (hu : r < 3*p^e) (hrp : ¬ p ∣ r)
    (ht : 0 < t) (hte : t ≤ e) (hz : (-2 : ZMod p)^r = 1)
    (hv : (p : ℤ)^t ∣ (bandIntegral r (bandLCM r)).eval (-2)-bandLCM r)
    (hnv : ¬ (p : ℤ)^(t+1) ∣ (bandIntegral r (bandLCM r)).eval (-2)-bandLCM r) :
    (conductorProduct (p^a*r)).natAbs.factorization p = t*p^a := by
  have hp : p.Prime := Fact.out
  obtain ⟨U,hU,hL⟩ := inflated_denominator (a := a) hp hp5 hl hu
  have hcon := inflated_value ha hl hL (-2)
  have hcon' := (pow_dvd_pow (p : ℤ) (show t+1 ≤ e+1 by omega)).trans hcon
  obtain ⟨v,hv⟩ := hv
  have hu0 : ¬ (p : ℤ) ∣ (U : ℤ) := by exact_mod_cast hU
  have hvu : ¬ (p : ℤ) ∣ v := by
    rw [hv, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))] at hnv
    exact hnv
  rw [hv, mul_left_comm (U : ℤ)] at hcon'
  have h := transfer_exact hcon' (power_exact (fun hd =>
    ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).elim hu0 hvu) hp.ne_zero)
  refine exact_depth (e := a+e) hp5 ?_ ?_ rfl hrp ht (by omega) ?_ h.1 h.2
  · rw [pow_add, ← mul_assoc, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ hl
  · rw [pow_add, ← mul_assoc, mul_comm 3, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hu (pow_pos hp.pos _)
  · rw [pow_mul, ZMod.pow_card_pow, hz]


/-- The singular residue at 11 gives the exact full-product valuation at
all heights over the degree-25 seed, including every square 25·11^(2k). -/
theorem eleven_tower (a : ℕ) (ha : 0 < a) :
    (conductorProduct (11^a*25)).natAbs.factorization 11 = 11^a := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hval : (bandIntegral 25 (bandLCM 25)).eval (-2) - bandLCM 25 = -23630974597488192 := by
    simp only [bandIntegral, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
      add_sub_cancel_left]
    decide
  have h := tower_depth (p := 11) (e := 1) (t := 1) (r := 25) (by decide) ha
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rw [hval]; decide) (by rw [hval]; decide)
  simpa using h

end Yamamura.Research.RamifiedBandContact

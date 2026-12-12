module

public import Yamamura.Research.FirstBandLocalSquare
public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.Tactic.FieldSimp

/-! Link the first-band p-adic square to the actual fixed truncated-log polynomial. -/

namespace Yamamura.Research.SimultaneousFirstBand

open Polynomial Finset

private theorem clears_actual_harmonic {K : Type*} [Field K] [CharZero K]
    {n L : ℕ} (hL : ∀ j, 1 ≤ j → j ≤ n → j ∣ L) :
    clearedPoly K n L = C (L:K) * ((Yamamura.truncatedLog n).map (algebraMap ℚ K)) := by
  have hIcc : Icc 1 n = Ico 1 (n+1) := by
    ext j
    simp only [mem_Icc,mem_Ico]
    omega
  rw [clearedPoly,hIcc,sum_Ico_eq_sum_range,Nat.add_sub_cancel,
    Yamamura.truncatedLog,Polynomial.map_add,Polynomial.map_one,Polynomial.map_sum,mul_add,mul_one,
    mul_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hdiv := hL (j+1) (by omega) (by have := mem_range.mp hj; omega)
  have hmap : algebraMap ℚ K ((1:ℚ)/((j+1:ℕ):ℚ)) = (1:K)/((j+1:ℕ):K) := by simp
  rw [Nat.add_comm 1 j, ← C_mul_X_pow_eq_monomial, Polynomial.map_mul, map_C,
    Polynomial.map_pow, map_X, hmap, ← mul_assoc, ← C_mul, Nat.cast_div_charZero hdiv]
  have hh : (L:K)/((j+1:ℕ):K) = (L:K)*(1/((j+1:ℕ):K)) := by ring
  rw [hh]

private theorem actual_harmonic_derivative {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) :
    ((Yamamura.truncatedLog n).map (algebraMap ℚ K)).derivative = criticalPoly K (n-1) := by
  have hq : (Yamamura.truncatedLog n).derivative = ∑ i ∈ range n, (X : ℚ[X])^i := by
    rw [Yamamura.truncatedLog,derivative_add,derivative_one,zero_add,derivative_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [derivative_C_mul,derivative_X_pow_succ,← mul_assoc,← map_mul,
      Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ hj,map_one,one_mul]
  rw [derivative_map,hq,criticalPoly,Nat.sub_add_cancel (by omega),
    Polynomial.map_sum]
  simp

private theorem degree_and_leading {K : Type*} [Field K] [CharZero K]
    {n L : ℕ} (hn : 0 < n) (hL0 : L ≠ 0)
    (hL : ∀ j, 1 ≤ j → j ≤ n → j ∣ L) :
    let F := (Yamamura.truncatedLog n).map (algebraMap ℚ K)
    F.natDegree = n ∧ F.leadingCoeff = (n:K)⁻¹ := by
  let F := (Yamamura.truncatedLog n).map (algebraMap ℚ K)
  let A := clearedPoly K n L
  have hLk : (L:K) ≠ 0 := by exact_mod_cast hL0
  have hnk : (n:K) ≠ 0 := by exact_mod_cast hn.ne'
  have hAn : A.coeff n = (L:K)/(n:K) := by
    rw [← Nat.cast_div_charZero (hL n hn le_rfl)]
    simp only [A,clearedPoly,coeff_add,coeff_C,ite_eq_right hn.ne',zero_add]
    rw [finsetSum_coeff,Finset.sum_eq_single n]
    · exact coeff_monomial_same _ _
    · intro j _ hj
      exact coeff_monomial_of_ne (((L/j : ℕ) : K)) (Ne.symm hj)
    · intro hmem
      exact (hmem (mem_Icc.mpr ⟨hn,le_rfl⟩)).elim
  have hA_le : A.natDegree ≤ n := by
    unfold A clearedPoly
    apply natDegree_add_le_of_degree_le (by simp)
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (mem_Icc.mp hj).2
  have hAdeg : A.natDegree = n :=
    le_antisymm hA_le (le_natDegree_of_ne_zero (hAn ▸ div_ne_zero hLk hnk))
  have hscale : A = C (L:K)*F := clears_actual_harmonic hL
  have hFdeg : F.natDegree = n := by
    simpa only [hscale,natDegree_C_mul hLk] using hAdeg
  refine ⟨hFdeg,?_⟩
  rw [hscale,coeff_C_mul,div_eq_mul_inv] at hAn
  change F.coeff F.natDegree = _
  rw [hFdeg]
  exact mul_left_cancel₀ hLk hAn

private theorem odd_square_discr_sign {K : Type*} [Field K] {s : ℕ} (hs : Odd s) :
    (-1 : K) ^ ((s^2)*(s^2-1)/2) = 1 ∧ ∃ m : ℕ, s^2-1 = 2*m := by
  obtain ⟨a,ha⟩ := hs
  have hh : s^2 = 4*(a^2+a)+1 := by rw [ha]; ring
  have he : s^2-1 = 4*(a^2+a) := by omega
  constructor
  · have hpow : (s^2)*(s^2-1) = (s^2*(a^2+a)*2)*2 := by rw [he]; ring
    rw [hpow,Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.mul_comm _ 2,pow_mul]
    simp
  · exact ⟨2*(a^2+a), by rw [he]; ring⟩

private theorem discr_map_positive {K E : Type*} [Field K] [Field E]
    (φ : K →+* E) {f : K[X]} (hf : 0 < f.degree) :
    (f.map φ).discr = φ f.discr := by
  have hnd : (f.map φ).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective φ.injective f
  have hfm : 0 < (f.map φ).degree := natDegree_pos_iff_degree_pos.mp
    (hnd ▸ natDegree_pos_iff_degree_pos.mpr hf)
  have h1 := Polynomial.resultant_deriv hf
  have h2 := Polynomial.resultant_deriv hfm
  have h3 := congrArg φ h1
  rw [hnd,derivative_map,resultant_map_map,leadingCoeff_map_of_injective φ.injective] at h2
  simp only [map_mul,map_pow,map_neg,map_one] at h3
  have hn : f ≠ 0 := by intro h; simp [h] at hf
  have hl : φ f.leadingCoeff ≠ 0 :=
    fun h ↦ (leadingCoeff_ne_zero.mpr hn) (φ.injective (h.trans φ.map_zero.symm))
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hl)
    (h2.symm.trans h3)

/-- A square first-band norm proves that the actual mapped discriminant
is square, not just that its residue or one critical layer is square. -/
public theorem actual_discr_square_of_cleared_resultant {p s L : ℕ}
    [Fact p.Prime] (hs : Odd s) (hL0 : L ≠ 0)
    (hL : ∀ j, 1 ≤ j → j ≤ s^2 → j ∣ L)
    (hW : IsSquare ((criticalPoly (ℤ_[p]) (s^2-1)).resultant
      (clearedPoly (ℤ_[p]) (s^2) L) (s^2-1) (s^2))) :
    IsSquare (algebraMap ℚ ℚ_[p] (Yamamura.truncatedLog (s^2)).discr) := by
  let K := ℚ_[p]
  let n := s^2
  let F := (Yamamura.truncatedLog n).map (algebraMap ℚ K)
  let G := criticalPoly K (n-1)
  let A := clearedPoly K n L
  let W := G.resultant A (n-1) n
  have hs0 : 0 < s := by obtain ⟨a,ha⟩ := hs; omega
  have hn : 0 < n := pow_pos hs0 _
  have hLk : (L:K) ≠ 0 := by exact_mod_cast hL0
  have hnk : (n:K) ≠ 0 := by exact_mod_cast hn.ne'
  have ⟨hFdeg, hlead⟩ := degree_and_leading (K := K) hn hL0 hL
  have hFder : F.derivative = G := actual_harmonic_derivative hn
  have hA : A = C (L:K)*F := clears_actual_harmonic hL
  obtain ⟨hsign, m, hm⟩ := odd_square_discr_sign (K := K) hs
  have hGmap :
      (criticalPoly (ℤ_[p]) (n-1)).map PadicInt.Coe.ringHom = G := by
    simp [G,criticalPoly,Polynomial.map_sum]
  have hAmap :
      (clearedPoly (ℤ_[p]) n L).map PadicInt.Coe.ringHom = A := by
    simp [A,clearedPoly,Polynomial.map_sum]
  have hWsq : IsSquare W := by
    change IsSquare (G.resultant A (n-1) n)
    rw [← hGmap, ← hAmap, resultant_map_map]
    exact IsSquare.map PadicInt.Coe.ringHom hW
  have hdeg : 0 < F.degree := natDegree_pos_iff_degree_pos.mp (hFdeg ▸ hn)
  have hres := Polynomial.resultant_deriv hdeg
  rw [hFdeg,hFder,hsign,one_mul,hlead] at hres
  have hsign2 : (-1 : K)^(n*(n-1)) = 1 := by
    change (-1 : K)^((s^2)*(s^2-1)) = _
    rw [hm, ← Nat.mul_assoc, pow_mul]
    simp
  have hres' : G.resultant F (n-1) n = (n:K)⁻¹ * F.discr := by
    rw [← hres, resultant_comm F G n (n-1), hsign2,one_mul]
  have hw : W = (L:K)^(n-1) * ((n:K)⁻¹ * F.discr) := by
    change G.resultant A (n-1) n = _
    rw [hA,resultant_C_mul_right,hres']
  have hformula : F.discr = (n:K)*(((L:K)^(n-1))⁻¹)*W := by
    rw [hw]
    field_simp
  have hnSq : IsSquare (n:K) := by
    change IsSquare ((s^2 : ℕ) : K)
    rw [Nat.cast_pow]
    exact IsSquare.sq _
  have hLSq : IsSquare (((L:K)^(n-1))⁻¹) := by
    change IsSquare (((L:K)^(s^2-1))⁻¹)
    rw [hm, Nat.mul_comm 2 m,pow_mul,← inv_pow]
    exact IsSquare.sq _
  have hqd : 0 < (Yamamura.truncatedLog n).degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [← natDegree_map_eq_of_injective (algebraMap ℚ K).injective,hFdeg]
    exact hn
  rw [← discr_map_positive _ hqd]
  change IsSquare F.discr
  rw [hformula]
  exact (hnSq.mul hLSq).mul hWsq

/-- For every finite family of odd probes and every threshold H, a
whole actual Q3 block beyond H has locally square discriminants. -/
public theorem actual_discr_entire_q3_blocks {ι : Type*} [Fintype ι]
    (p b : ι → ℕ) (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 3 ≤ p i)
    (hb : ∀ i, p i ≤ 2^b i) {H : ℕ} (hH : 0 < H) :
    ∃ k : ℕ, H ≤ k ∧ k ≤ H * (∏ i, (8*b i)) ∧
      ∀ s : ℕ, Odd s → 3*2^k ≤ 2*s^2 → 4*s^2 < 7*2^k →
        ∀ i, letI : Fact ((p i).Prime) := ⟨hp i⟩
             IsSquare (algebraMap ℚ ℚ_[p i] (Yamamura.truncatedLog (s^2)).discr) := by
  obtain ⟨k,hk,hu,hret⟩ := entire_blocks_without_contacts p b hp hb hH
  refine ⟨k,hk,hu,?_⟩
  intro s hs hl hr i
  let _ : Fact ((p i).Prime) := ⟨hp i⟩
  let n := s^2
  let L := (Icc 1 n).lcm id
  have hL : L ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro j hj
    change j ≠ 0
    have := (mem_Icc.mp hj).1
    omega
  have hd : ∀ j : ℕ, 1 ≤ j → j ≤ n → j ∣ L :=
    fun _ ha hb ↦ Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ha,hb⟩)
  obtain ⟨e,_,he,_,hmon,hc⟩ := hret n hl hr i
  obtain ⟨_,m,hm⟩ := odd_square_discr_sign (K := ℚ_[p i]) hs
  have h2 : (2 : ZMod (p i)) ≠ 0 := by
    intro hz
    have hv := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 (p i)).mp hz)
    have := hodd i
    omega
  exact actual_discr_square_of_cleared_resultant hs hL hd
    (critical_resultant_square_of_monomial h2 hm he hc hmon)

/-- The block result is not vacuous: construct an odd square in every
third quartile with dyadic index at least eight. -/
public theorem odd_square_in_q3 {k : ℕ} (hk : 8 ≤ k) :
    ∃ s : ℕ, Odd s ∧ 3*2^k ≤ 2*s^2 ∧ 4*s^2 < 7*2^k := by
  let a := k/2-2
  let t : ℕ := 2^a
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hkshape : k = a+a+4+k%2 := by dsimp [a]; omega
  have hshape : (2:ℕ)^k = 16*t^2*2^(k%2) := by
    calc
      _ = 2^(a+a+4+k%2) := congrArg (fun j : ℕ ↦ 2^j) hkshape
      _ = _ := by rw [pow_add,pow_add,pow_add]; simp [t,pow_two]; ring
  have ht4 : 4 ≤ t := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ha
  have ht : 4*t ≤ t^2 := by simpa [pow_two] using Nat.mul_le_mul_right t ht4
  obtain ⟨u,hu⟩ : 2 ∣ t := dvd_pow_self 2 (by omega)
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h | h
  · rw [h,pow_zero,mul_one] at hshape
    refine ⟨5*t+1,⟨5*u,by omega⟩,?_⟩
    rw [hshape]
    constructor <;> nlinarith
  · rw [h,pow_one] at hshape
    refine ⟨7*t+1,⟨7*u,by omega⟩,?_⟩
    rw [hshape]
    constructor <;> nlinarith

/-- Nonvacuous unbounded examples of the fixed finite-bank obstruction
for the actual rational discriminant at the requested odd primes. -/
public theorem arbitrarily_late_odd_local_squares {ι : Type*} [Fintype ι]
    (p b : ι → ℕ) (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 3 ≤ p i)
    (hb : ∀ i, p i ≤ 2^b i) (H : ℕ) :
    ∃ k s : ℕ, H ≤ k ∧ Odd s ∧ 3*2^k ≤ 2*s^2 ∧ 4*s^2 < 7*2^k ∧
      ∀ i, letI : Fact ((p i).Prime) := ⟨hp i⟩
           IsSquare (algebraMap ℚ ℚ_[p i] (Yamamura.truncatedLog (s^2)).discr) := by
  obtain ⟨k,hk,_,h⟩ := actual_discr_entire_q3_blocks p b hp hodd hb
    (H:= max H 8) (by omega)
  obtain ⟨s,hs,hl,hr⟩ := odd_square_in_q3 ((le_max_right _ _).trans hk)
  exact ⟨k,s,(le_max_left _ _).trans hk,hs,hl,hr,h s hs hl hr⟩

end Yamamura.Research.SimultaneousFirstBand

module

public import Yamamura.Research.FirstBandCharacter
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.NormNum.LegendreSymbol
import all Yamamura.Research.EffectiveGrhNonsquare

/-! The usual character at an even power of an inert prime is one.
Taking roots of the interval endpoints recovers the character at an odd
power of each odd base, using the original two Chebyshev functions. -/

@[expose] public section
namespace Yamamura.Research.FirstBandRootIntervals

open EffectiveGrhNonsquare FirstBandCharacter
open scoped ArithmeticFunction.vonMangoldt

def rootWindow (n h : ℕ) : Finset ℕ :=
  Finset.Ioc (Nat.nthRoot h (n/2)) (Nat.nthRoot h n)

theorem mem_rootWindow {n h k : ℕ} (hh : 0 < h) :
    k ∈ rootWindow n h ↔ n < 2*k^h ∧ k^h ≤ n := by
  rw [rootWindow, Finset.mem_Ioc, Nat.nthRoot_lt_iff hh.ne', Nat.le_nthRoot_iff hh.ne']
  omega

noncomputable def oddDefect (d n h : ℕ) : ℝ :=
  ∑ k ∈ (rootWindow n h).filter Odd, (1 - (jacobiSym (k:ℤ) d : ℝ)) * Λ k

private theorem zero_iff {d n h : ℕ} :
    oddDefect d n h = 0 ↔
      ∀ k ∈ rootWindow n h, Odd k → IsPrimePow k → jacobiSym (k:ℤ) d = 1 := by
  have hnon (k : ℕ) : 0 ≤ (1 - (jacobiSym (k:ℤ) d : ℝ))*Λ k := by
    apply mul_nonneg _ ArithmeticFunction.vonMangoldt_nonneg
    rcases jacobiSym.trichotomy (k:ℤ) d with hv | hv | hv <;> rw [hv] <;> norm_num
  rw [oddDefect, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnon k)]
  constructor
  · intro hz k hk ho hpp
    have h := (mul_eq_zero.mp (hz k (Finset.mem_filter.mpr ⟨hk,ho⟩))).resolve_right
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mpr hpp)
    have he := (sub_eq_zero.mp h).symm
    exact_mod_cast he
  · intro hall k hk
    obtain ⟨hm,ho⟩ := Finset.mem_filter.mp hk
    by_cases hp : IsPrimePow k
    · rw [hall k hm ho hp, Int.cast_one, sub_self, zero_mul]
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp, mul_zero]

/-- A finite list of root scales detects every nonsplit odd base, including
those visible only to even exponents in the original interval. -/
theorem split_iff_root_defects {d n : ℕ} :
    (∀ p e : ℕ, p.Prime → p ≠ 2 → 0 < e → p^e ≤ n → n < 2*p^e → jacobiSym (p:ℤ) d = 1) ↔
      ∀ j ≤ Nat.log 2 (Nat.log 2 n), oddDefect d n (2^j) = 0 := by
  constructor
  · intro hall j _
    apply zero_iff.mpr
    intro k hk ho hpp
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff k).mp hpp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) ((show Even 2 by decide).pow_of_ne_zero he.ne')
    obtain ⟨hh,hl⟩ := (mem_rootWindow (by positivity)).mp hk
    rw [← pow_mul] at hh hl
    rw [Nat.cast_pow, jacobiSym.pow_left,
      hall p (e*2^j) hp hp2 (Nat.mul_pos he (by positivity)) hl hh, one_pow]
  · intro hall p e hp hp2 he hl hh
    obtain ⟨j,r,hr,her⟩ := Nat.exists_eq_two_pow_mul_odd he.ne'
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    have hle : 2^j ≤ e := by
      rw [her]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr0)
    have hj : j ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by decide)
      (hle.trans (Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le e).trans hl)))
    have hpow : (p^r)^(2^j) = p^e := by rw [← pow_mul, mul_comm, ← her]
    have hmem : p^r ∈ rootWindow n (2^j) :=
      (mem_rootWindow (by positivity)).mpr (by rw [hpow]; exact ⟨hh,hl⟩)
    have hor : Odd (p^r) := (hp.eq_two_or_odd'.resolve_left hp2).pow
    have hvalue := zero_iff.mp (hall _ hj) (p^r) hmem hor
      ((isPrimePow_nat_iff _).mpr ⟨p,r,hp,Nat.pos_of_ne_zero hr0,rfl⟩)
    rw [Nat.cast_pow, jacobiSym.pow_left] at hvalue
    rcases jacobiSym.trichotomy (p:ℤ) d with hv | hv | hv
    · rw [hv, zero_pow hr0] at hvalue
      omega
    · exact hv
    · rw [hv, hr.neg_one_pow] at hvalue
      omega

private theorem char_odd {d k : ℕ} (hd : d % 4 = 1) (ho : Odd k) :
    kroneckerQuad d k = jacobiSym (k:ℤ) d := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at ho
  have hf : k.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h))
  simp only [kroneckerQuad, hk0, ↓reduceIte, hf, pow_zero, Nat.div_one, one_mul]
  exact jacobiSym.quadratic_reciprocity_one_mod_four hd ho

private theorem dyadic_member {n h k : ℕ} (hh : 0 < h) (hk : k ∈ rootWindow n h)
    (ho : ¬ Odd k) (hpp : IsPrimePow k) :
    ∃ a : ℕ, 0 < a ∧ k = 2^a ∧ a*h = Nat.log 2 n := by
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff k).mp hpp
  obtain rfl | hpodd := hp.eq_two_or_odd'
  · obtain ⟨hu,hl⟩ := (mem_rootWindow hh).mp hk
    rw [← pow_mul] at hu hl
    exact ⟨a,ha,rfl,(Nat.log_eq_of_pow_le_of_lt_pow hl (by simpa [pow_succ'] using hu)).symm⟩
  · exact (ho hpodd.pow).elim

noncomputable def dyadicTerm (d n h : ℕ) : ℝ :=
  if h ∣ Nat.log 2 n then
    (1 - ((if d % 8 = 1 then (1:ℤ) else -1)^(Nat.log 2 n / h) : ℤ)) * Real.log 2
  else 0

private theorem dyadic_sum {d n h : ℕ} (hn : 2 ≤ n) (hh : 0 < h) :
    ∑ k ∈ (rootWindow n h).filter (fun k => ¬ Odd k), (1 - (kroneckerQuad d k : ℝ))*Λ k =
      dyadicTerm d n h := by
  let E := Nat.log 2 n
  have hE : 0 < E := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (by simpa using hn)
  by_cases he : h ∣ E
  · let a := E/h
    have haE : a*h = E := Nat.div_mul_cancel he
    have ha : a ≠ 0 := by intro ha; rw [ha,zero_mul] at haE; omega
    have hmem : 2^a ∈ (rootWindow n h).filter (fun k => ¬ Odd k) := by
      apply Finset.mem_filter.mpr
      refine ⟨(mem_rootWindow hh).mpr ?_, fun ho =>
        (Nat.not_even_iff_odd.mpr ho) ((show Even 2 by decide).pow_of_ne_zero ha)⟩
      rw [← pow_mul, haE]
      exact ⟨by simpa [E,pow_succ'] using Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) n,
        Nat.pow_log_le_self 2 (by omega)⟩
    rw [dyadicTerm, ite_eq_left he, Finset.sum_eq_single (2^a)]
    · rw [character_two_pow, ArithmeticFunction.vonMangoldt_apply_pow ha,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
    · intro k hk hne
      apply mul_eq_zero_of_right
      apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      intro hpp
      obtain ⟨hk',ho⟩ := Finset.mem_filter.mp hk
      obtain ⟨b,_,hkb,hb⟩ := dyadic_member hh hk' ho hpp
      have hba : b = a := Nat.eq_of_mul_eq_mul_right hh (hb.trans haE.symm)
      exact hne (hkb.trans (congrArg (fun x => 2^x) hba))
    · exact fun hm => (hm hmem).elim
  · rw [dyadicTerm, ite_eq_right he]
    apply Finset.sum_eq_zero
    intro k hk
    apply mul_eq_zero_of_right
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    intro hpp
    obtain ⟨hk',ho⟩ := Finset.mem_filter.mp hk
    obtain ⟨b,_,_,hb⟩ := dyadic_member hh hk' ho hpp
    exact he ⟨b,hb.symm.trans (mul_comm b h)⟩

/-- The ordinary two-function comparison on the integer root endpoints. -/
noncomputable def psiDefect (d n h : ℕ) : ℝ :=
  let l := Nat.nthRoot h (n/2)
  let u := Nat.nthRoot h n
  2*(Chebyshev.psi u - Chebyshev.psi l) - (psiQuad d u - psiQuad d l)

theorem rooted_psi {d n h : ℕ} (hn : 2 ≤ n) (hh : 0 < h) (hd4 : d % 4 = 1) :
    psiDefect d n h = oddDefect d n h + dyadicTerm d n h := by
  let l := Nat.nthRoot h (n/2)
  let u := Nat.nthRoot h n
  have hlu : l ≤ u := (Nat.le_nthRoot_iff hh.ne').mpr
    ((Nat.pow_nthRoot_le (.inl hh.ne')).trans (Nat.div_le_self n 2))
  have interval (f : ℕ → ℝ) :
      (∑ k ∈ Finset.Ioc 0 u, f k) - ∑ k ∈ Finset.Ioc 0 l, f k = ∑ k ∈ rootWindow n h, f k := by
    rw [← Finset.sum_sdiff_eq_sub (Finset.Ioc_subset_Ioc_right hlu)]
    congr 1
    ext k
    change k ∈ Finset.Ioc 0 u \ Finset.Ioc 0 l ↔ k ∈ Finset.Ioc l u
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  change 2*(Chebyshev.psi u - Chebyshev.psi l) - (psiQuad d u - psiQuad d l) = _
  simp only [Chebyshev.psi,psiQuad,Nat.floor_natCast,interval,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ rootWindow n h, (1-(kroneckerQuad d k : ℝ))*Λ k := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [← Finset.sum_filter_add_sum_filter_not (rootWindow n h) Odd, dyadic_sum hn hh]
      apply congrArg (· + dyadicTerm d n h)
      apply Finset.sum_congr rfl
      intro k hk
      rw [char_odd hd4 (Finset.mem_filter.mp hk).2]

/-- Exact equivalence with the complete first-band odd-base test.
Only integral endpoints of the existing `ψ` functions occur. -/
theorem split_iff_psi {n d : ℕ} (hn : 2 ≤ n) (hd4 : d % 4 = 1) :
    (∀ p e : ℕ, p.Prime → p ≠ 2 → 0 < e → p^e ≤ n → n < 2*p^e → jacobiSym (p:ℤ) d = 1) ↔
      ∀ j ≤ Nat.log 2 (Nat.log 2 n), psiDefect d n (2^j) = dyadicTerm d n (2^j) := by
  rw [split_iff_root_defects]
  apply forall_congr' fun j => forall_congr' fun _ => ?_
  rw [rooted_psi hn (by positivity) hd4, add_eq_right]

/-- A discrepancy on any of these finitely many scales establishes the
fixed Galois-group conclusion at the prescribed degree. -/
theorem symmetric_of_root_interval {d n t j : ℕ} (hn : 12 ≤ n) (hnt : n = d*t^2)
    (hs : Squarefree d) (h4 : n % 4 = 1) (hd4 : d % 4 = 1) (hj : j ≤ Nat.log 2 (Nat.log 2 n))
    (h : psiDefect d n (2^j) ≠ dyadicTerm d n (2^j)) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  apply DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare (by omega) _ (OddSquare.alternating (Or.inr hn))
  intro hdisc
  apply h
  exact (split_iff_psi (by omega) hd4).mp
    (fun p e hp hp2 he hl hu => (split_base hp hp2 he hl hu hnt hs h4 hd4 hdisc).2) j hj

/-- The original inert base has even exponent and is detected in the fourth-root
interval, whose only integer is three. -/
theorem fourth_root_153 :
    jacobiSym 81 17 = 1 ∧ dyadicTerm 17 153 4 = 0 ∧ psiDefect 17 153 4 = 2*Real.log 3 := by
  have hD : dyadicTerm 17 153 4 = 0 := by
    rw [dyadicTerm, ite_eq_right (show ¬4 ∣ Nat.log 2 153 by decide)]
  refine ⟨by norm_num,hD,?_⟩
  have hw : (rootWindow 153 4).filter Odd = {3} := by decide
  rw [rooted_psi (by decide) (by decide) (by decide), hD, add_zero, oddDefect, hw,
    Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
  norm_num

end Yamamura.Research.FirstBandRootIntervals

module

public import Yamamura.Research.CheapKernel
import all Yamamura.Research.CheapKernel
import all Yamamura.Research.EffectiveGrhNonsquare

/-! # A first-band estimate with a splitting restriction

The input on primes is needed only at primes splitting in ℚ(√q).
It is supplied for real quadratic content by the paper argument.
The two explicit analytic hypotheses are unchanged from #252.
-/

public section
namespace Yamamura.Research.SplitContent
open Yamamura.Research.EffectiveGrhNonsquare
open Yamamura.Research.CheapKernel
open scoped Chebyshev ArithmeticFunction.vonMangoldt

private theorem kron_le_one (d m : ℕ) : kroneckerQuad d m ≤ 1 := by
  unfold kroneckerQuad
  split_ifs with hm h8
  · omega
  · simp only [one_pow, one_mul]
    rcases jacobiSym.trichotomy (d : ℤ) (m / 2 ^ m.factorization 2) with h | h | h <;> omega
  · have hpow : (-1 : ℤ) ^ m.factorization 2 = 1 ∨ (-1 : ℤ) ^ m.factorization 2 = -1 :=
      neg_one_pow_eq_or ℤ (m.factorization 2)
    rcases hpow with hp | hp <;>
      rcases jacobiSym.trichotomy (d : ℤ) (m / 2 ^ m.factorization 2) with h | h | h <;>
      simp [hp, h]

private theorem split_interval_bound {n q d : ℕ} (hn4 : 4 ≤ n) (hnp : ¬ n.Prime)
    (hsplit : ∀ p : ℕ, p.Prime → n / 2 < p → p < n → IsSquare (q : ZMod p) →
      ¬p ∣ d ∧ IsSquare (d : ZMod p)) :
    (psiQuad q n - psiQuad q ((n : ℝ) / 2)) +
      2 * (Chebyshev.psi n - Chebyshev.psi ((n : ℝ) / 2)) -
      (psiQuad d n - psiQuad d ((n : ℝ) / 2)) -
      (psiQuad (q*d) n - psiQuad (q*d) ((n : ℝ) / 2)) ≤
      4 * (Chebyshev.psi n - Chebyshev.theta n) := by
  have hsub : Finset.Ioc 0 (n / 2) ⊆ Finset.Ioc 0 n :=
    Finset.Ioc_subset_Ioc_right (Nat.div_le_self n 2)
  have hsdiff : Finset.Ioc 0 n \ Finset.Ioc 0 (n / 2) = Finset.Ioc (n / 2) n := by
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have hK (a : ℕ) : psiQuad a n - psiQuad a ((n : ℝ) / 2) =
      ∑ m ∈ Finset.Ioc (n / 2) n, (1 + (kroneckerQuad a m : ℝ)) * Λ m := by
    unfold psiQuad
    rw [Nat.floor_natCast, natFloor_div_two, ← Finset.sum_sdiff_eq_sub hsub, hsdiff]
  have hP : Chebyshev.psi n - Chebyshev.psi ((n : ℝ) / 2) =
      ∑ m ∈ Finset.Ioc (n / 2) n, Λ m := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, natFloor_div_two, ← Finset.sum_sdiff_eq_sub hsub, hsdiff]
  have hT : Chebyshev.theta n - Chebyshev.theta ((n : ℝ) / 2) =
      ∑ p ∈ (Finset.Ioc (n / 2) n).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, natFloor_div_two]
    have hsub' : (Finset.Ioc 0 (n / 2)).filter Nat.Prime ⊆ (Finset.Ioc 0 n).filter Nat.Prime :=
      Finset.filter_subset_filter _ hsub
    rw [← Finset.sum_sdiff_eq_sub hsub']
    congr 1
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hmp : m.Prime <;> simp [hmp]; omega
  refine le_trans (b := 4 * ((Chebyshev.psi n - Chebyshev.psi ((n : ℝ) / 2)) -
    (Chebyshev.theta n - Chebyshev.theta ((n : ℝ) / 2)))) ?_ ?_
  · rw [hK, hK, hK, hP, hT, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hpmem
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hpmem
    by_cases hp : p.Prime
    · have hlt : p < n := lt_of_le_of_ne hle (fun heq => hnp (heq ▸ hp))
      have hp2 : p ≠ 2 := by omega
      have : Fact p.Prime := ⟨hp⟩
      rw [ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp,
        kroneckerQuad_prime_eq_legendreSym hp hp2,
        kroneckerQuad_prime_eq_legendreSym hp hp2,
        kroneckerQuad_prime_eq_legendreSym hp hp2,
        Nat.cast_mul, legendreSym.mul]
      by_cases hq : IsSquare (q : ZMod p)
      · obtain ⟨hd, hsq⟩ := hsplit p hp hgt hlt hq
        have hd0 : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        rw [(legendreSym.eq_one_iff' p hd0).mpr hsq]
        push_cast
        exact le_of_eq (by ring)
      · rw [(legendreSym.eq_neg_one_iff' p).mpr hq]
        push_cast
        exact le_of_eq (by ring)
    · rw [ite_eq_right hp]
      have hq : (kroneckerQuad q p : ℝ) ≤ 1 := by exact_mod_cast kron_le_one q p
      have hd : (-1 : ℝ) ≤ (kroneckerQuad d p : ℝ) := by exact_mod_cast kroneckerQuad_ge_neg_one d p
      have hqd : (-1 : ℝ) ≤ (kroneckerQuad (q*d) p : ℝ) := by
        exact_mod_cast kroneckerQuad_ge_neg_one (q*d) p
      have hΛ : 0 ≤ Λ p := ArithmeticFunction.vonMangoldt_nonneg
      linarith only [mul_le_mul_of_nonneg_right hq hΛ, mul_le_mul_of_nonneg_right hd hΛ,
        mul_le_mul_of_nonneg_right hqd hΛ]
  · linarith [Chebyshev.theta_le_psi ((n : ℝ) / 2)]

/-- A nontrivial squarefree conductor that is a square unit at all
upper-half primes splitting in ℚ(√q) must be exponentially large. -/
theorem log_split_kernel_bound (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {n q d : ℕ} (hn : 1284239^2 ≤ n) (hnp : ¬n.Prime)
    (hq : q.Prime) (hq4 : q % 4 = 1) (hqn : q^2 ≤ n) (hqd : ¬q ∣ d)
    (hdsf : Squarefree d) (hdgt : 1 < d) (hdmod : d % 4 = 1)
    (hsplit : ∀ p : ℕ, p.Prime → n / 2 < p → p < n → IsSquare (q : ZMod p) →
      ¬p ∣ d ∧ IsSquare (d : ZMod p)) :
    Real.sqrt n / 2 < Real.log n * Real.log d := by
  set x : ℝ := (n : ℝ)
  have hx : (1284239 : ℝ)^2 ≤ x := by dsimp [x]; exact_mod_cast hn
  obtain ⟨hJ, hJ2⟩ := large_range hx
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hdgt.le)
  have hx0 : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hqgt := hq.one_lt
  have hqdsf : Squarefree (q*d) :=
    squarefree_mul_iff.mpr ⟨hq.prime.irreducible.isRelPrime_iff_not_dvd.mpr hqd, hq.squarefree, hdsf⟩
  have hqd4 : (q*d) % 4 = 1 := by rw [Nat.mul_mod, hq4, hdmod]
  have hqdgt : 1 < q*d := by nlinarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlogqd : Real.log (↑(q*d : ℕ) : ℝ) = Real.log q + Real.log d := by
    rw [Nat.cast_mul, Real.log_mul hqpos.ne' hdpos.ne']
  have hlogq : 2 * Real.log q ≤ Real.log x := by
    have h := Real.log_le_log (pow_pos hqpos 2) (show (q : ℝ)^2 ≤ x by dsimp [x]; exact_mod_cast hqn)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h1 := split_interval_bound (by omega) hnp hsplit
  have h2 := powersBound (x := x) (by linarith)
  have hS1 := (abs_le.mp (schBound (x := x) (u := x) (by linarith) le_rfl hS)).1
  have hS2 := (abs_le.mp (schBound (x := x) (u := x/2) (by linarith) (by linarith) hS)).2
  have hQ1 := (abs_le.mp (quadBound (x := x) (u := x) (by linarith) le_rfl hGM
    hq.squarefree hqgt hq4)).1
  have hQ2 := (abs_le.mp (quadBound (x := x) (u := x/2) (by linarith) (by linarith)
    hGM hq.squarefree hqgt hq4)).2
  have hD1 := (abs_le.mp (quadBound (x := x) (u := x) (by linarith) le_rfl hGM
    hdsf hdgt hdmod)).2
  have hD2 := (abs_le.mp (quadBound (x := x) (u := x/2) (by linarith) (by linarith)
    hGM hdsf hdgt hdmod)).1
  have hQD1 := (abs_le.mp (quadBound (x := x) (u := x) (by linarith) le_rfl hGM
    hqdsf hqdgt hqd4)).2
  have hQD2 := (abs_le.mp (quadBound (x := x) (u := x/2) (by linarith) (by linarith)
    hGM hqdsf hqdgt hqd4)).1
  rw [hlogqd] at hQD1 hQD2
  have hr : x / 2 ≤ Real.sqrt x *
      ((Real.log x / 3 + 4) * (2 * Real.log d + 2 * Real.log q) +
       2 * (Real.log x)^2 / 3 + 32 + 8 * Real.log x) := by
    linarith only [h1,h2,hS1,hS2,hQ1,hQ2,hD1,hD2,hQD1,hQD2]
  have hr' : Real.sqrt x / 2 ≤ (Real.log x / 3 + 4) * (2 * Real.log d + 2 * Real.log q) +
       2 * (Real.log x)^2 / 3 + 32 + 8 * Real.log x := by
    apply le_of_mul_le_mul_left _ hsqrt_pos
    rwa [← mul_div_assoc, Real.mul_self_sqrt hx0.le]
  have hm := mul_le_mul_of_nonneg_right
    (show Real.log x / 3 + 4 ≤ 10/21 * Real.log x by linarith only [hJ]) hlogd
  have hm' := mul_le_mul_of_nonneg_left hlogq (show 0 ≤ Real.log x / 3 + 4 by linarith)
  have hpol : (Real.log x)^2 + 12 * Real.log x + 32 ≤ 3/2 * (Real.log x)^2 := by
    nlinarith only [hJ, sq_nonneg (Real.log x - 28)]
  by_contra! hno
  linarith only [hr',hm,hm',hpol,hno,hJ2,hsqrt_pos]


private theorem power_cut {n d : ℕ} (hn : 1284239^2 ≤ n) (hd : 1 < d)
    (hlog : Real.sqrt n / 2 < Real.log n * Real.log d) : n^760 < d := by
  have hx : (1284239 : ℝ)^2 ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) := by linarith
  have hJ := (large_range hx).1
  have h7 : 1092 ≤ Real.exp 7 := by
    calc
      (1092 : ℝ) ≤ (2.718 : ℝ)^7 := by norm_num
      _ ≤ Real.exp 1 ^ (7 : ℕ) := by
        have hl : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        gcongr
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  have h : Real.log n / 28 ≤ Real.exp (Real.log n / 4 - 7) := by
    linarith [Real.add_one_le_exp (Real.log n / 4 - 7)]
  have hj : 39 * Real.log n ≤ Real.exp (Real.log n / 4) := by
    calc
      39 * Real.log n = 1092 * (Real.log n / 28) := by ring
      _ ≤ Real.exp 7 * Real.exp (Real.log n / 4 - 7) :=
        mul_le_mul h7 h (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hsq : (39 * Real.log n)^2 ≤ Real.sqrt n := by
    have hr : Real.exp (Real.log n / 4)^2 = Real.sqrt n := by
      rw [pow_two, ← Real.exp_add, show Real.log n / 4 + Real.log n / 4 = Real.log n / 2 by ring,
        Real.exp_half, Real.exp_log hx0]
    rw [← hr]
    gcongr
  by_contra! hsmall
  have hl := Real.log_le_log (show 0 < (d : ℝ) by exact_mod_cast (by omega : 0 < d))
    (show (d : ℝ) ≤ (n : ℝ)^760 by exact_mod_cast hsmall)
  rw [Real.log_pow] at hl
  norm_num at hl
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ Real.log n by linarith)
  linarith only [hm,hsq,hlog,sq_nonneg (Real.log n)]

/-- In particular a content g ≡ 5 mod 8 passing the split tests must
have squarefree kernel exceeding n^760 throughout the residual range.
The dyadic congruence and split tests for the actual content are paper inputs. -/
theorem exists_large_split_content_kernel (hS : SchoenfeldPsiBound)
    (hGM : GrenieMolteniQuadBound) {n q g : ℕ} (hn : 1284239^2 ≤ n) (hnp : ¬n.Prime)
    (hq : q.Prime) (hq4 : q % 4 = 1) (hqn : q^2 ≤ n) (hqg : ¬q ∣ g)
    (hg8 : g % 8 = 5)
    (hsplit : ∀ p : ℕ, p.Prime → n / 2 < p → p < n → IsSquare (q : ZMod p) →
      ¬p ∣ g ∧ IsSquare (g : ZMod p)) :
    ∃ d t : ℕ, g = d * t^2 ∧ Squarefree d ∧ n^760 < d ∧
      Real.sqrt n / 2 < Real.log n * Real.log d := by
  have hgns : ¬IsSquare g := by
    rintro ⟨a, rfl⟩
    rw [Nat.mul_mod] at hg8
    have hlt := Nat.mod_lt a (by decide : 0 < 8)
    generalize a % 8 = b at hg8 hlt
    interval_cases b <;> norm_num at hg8
  obtain ⟨d,t,hgt,hdsf,hdgt,hdmod,_⟩ :=
    exists_squarefree_part_mod_four (show g % 4 = 1 by omega) hgns
  have hdg : d ∣ g := ⟨t^2, hgt⟩
  have hqd : ¬ q ∣ d := fun h => hqg (h.trans hdg)
  have hlog := log_split_kernel_bound hS hGM hn hnp hq hq4 hqn hqd hdsf hdgt hdmod (by
    intro p hp hp1 hp2 hqsq
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hpg,hgsq⟩ := hsplit p hp hp1 hp2 hqsq
    have hpt : ¬p ∣ t := by
      intro h
      apply hpg
      rw [hgt, pow_two]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
    rw [hgt] at hgsq
    exact ⟨fun h => hpg (h.trans hdg), isSquare_of_mul_sq_zmod hpt hgsq⟩)
  exact ⟨d,t,hgt,hdsf,power_cut hn hdgt hlog,hlog⟩

end Yamamura.Research.SplitContent

module

public import Yamamura.Research.CharacteristicRepunit
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Prime.Factorial

/-! # Simultaneous second-band signs at a single arbitrarily large prime -/

@[expose] public section
namespace Yamamura.Research.SeedPattern

open Finset

def seed (d : ℕ) := 3*(2^d+1)

private lemma congruent {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym a n = jacobiSym b n := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_mod, ← Int.natCast_mod, show a%n = b%n from h]

private lemma twist {M p : ℕ} (hM : M ≠ 0) (hp : p.Prime) (ho : Odd p)
    {Q : ℕ} (h4 : Q ∣ M) (h4p : Q.Coprime p) :
    ∃ u : ℕ, u.Coprime M ∧ u ≡ 1 [MOD Q] ∧
      ∀ n : ℕ, n ∣ M → jacobiSym u n = (-1)^n.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    have := Nat.odd_iff.mp ho
    omega)
  let m := M / p^M.factorization p
  have hm : p^M.factorization p * m = M := Nat.ordProj_mul_ordCompl_eq_self M p
  obtain ⟨u,hu,h1⟩ := Nat.chineseRemainder (Nat.coprime_ordCompl hp hM) x.val 1
  have hj : jacobiSym u p = -1 := by
    rw [congruent hu, ← jacobiSym.legendreSym.to_jacobiSym]
    simpa only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val] using hx
  have hco : u.Coprime p := by
    by_contra h
    have hz := jacobiSym.eq_zero_iff.mpr
      (show p ≠ 0 ∧ (u : ℤ).gcd p ≠ 1 from
        ⟨hp.ne_zero, by rw [Int.gcd_natCast_natCast]; exact h⟩)
    omega
  have hco' : u.Coprime m := h1.gcd_eq.trans (Nat.coprime_one_left _).gcd_eq_one
  have hd (n : ℕ) (hdn : n ∣ M) (hn : n.Coprime p) : n ∣ m := by
    apply (hn.pow_right (M.factorization p)).dvd_of_dvd_mul_left
    rwa [hm]
  refine ⟨u,hm ▸ (hco.pow_right _).mul_right hco', h1.of_dvd (hd _ h4 h4p), ?_⟩
  intro n hn
  have hne : n ≠ 0 := ne_zero_of_dvd_ne_zero hM hn
  have hv := hd _ ((Nat.ordCompl_dvd n p).trans hn) (Nat.coprime_ordCompl hp hne).symm
  have hs := congruent (h1.of_dvd hv)
  have hc := jacobiSym.mul_right' (u:ℤ) (Nat.ordProj_pos n p).ne'
    (Nat.ordCompl_pos p hne).ne'
  rw [Nat.ordProj_mul_ordCompl_eq_self, jacobiSym.pow_right, hj, hs, Nat.cast_one,
    jacobiSym.one_left, mul_one] at hc
  exact hc

private theorem prescribe {M N : ℕ} (hM : M ≠ 0) (h4 : 4 * N.factorial ∣ M)
    (g : ℕ → Bool) (B : ℕ) (hall : ∀ i, 4 ≤ i → i ≤ B → seed i ∣ M) :
    ∃ a : ℕ, a.Coprime M ∧ a ≡ 1 [MOD 4 * N.factorial] ∧
      ∀ i, 4 ≤ i → N < i → i ≤ B → jacobiSym a (seed i) = if g i then -1 else 1 := by
  induction B with
  | zero => exact ⟨1,Nat.coprime_one_left _, Nat.ModEq.refl _,fun i hi _ h ↦ by omega⟩
  | succ B ih =>
    obtain ⟨a,ha,h1,he⟩ := ih fun i hi hi' ↦ hall i hi (by omega)
    by_cases h : 4 ≤ B+1 ∧ N < B+1
    · have hb := hall (B+1) h.1 le_rfl
      by_cases eq : jacobiSym a (seed (B+1)) = if g (B+1) then -1 else 1
      · refine ⟨a,ha,h1,fun i hi hN hu ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hu with rfl|hlt
        · exact eq
        exact he i hi hN (by omega)
      obtain ⟨p,hp,hv,hprev⟩ := CharacteristicRepunit.seed_private h.1
      have hpo : Odd p := by
        apply hp.odd_of_ne_two
        intro h2
        have hd := Nat.dvd_of_factorization_pos (show (seed (B+1)).factorization p ≠ 0 by
          change (3*(2^(B+1)+1):ℕ).factorization p ≠ 0
          have := Nat.odd_iff.mp hv
          omega)
        rw [h2,seed,pow_succ] at hd
        omega
      have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hpo
      have hNp : N < p := by
        by_contra! hn
        have := hp.two_le
        let j := B+1-(p-1)
        have hj : 0 < j := by unfold j; omega
        have hj' : j < B+1 := by unfold j; omega
        have heq : 2^(B+1) ≡ 2^j [MOD p] := by
          have hr := (Nat.ModEq.pow_card_sub_one_eq_one hp h2).mul_right (2^j)
          rwa [←pow_add,show p-1+j = B+1 by unfold j; omega,one_mul] at hr
        have hjj : seed (B+1) ≡ seed j [MOD p] :=
          (heq.add_right 1).mul_left 3
        apply hprev j hj hj'
        apply (hjj.dvd_iff (dvd_refl p)).mp
        exact Nat.dvd_of_factorization_pos (by
          unfold seed; have := Nat.odd_iff.mp hv; omega)
      have hQ : Nat.Coprime (4 * N.factorial) p := by
        apply (show Nat.Coprime 4 p from h2.pow_left 2).mul_left
        rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,hp.dvd_factorial]
        omega
      obtain ⟨u,hu,hu1,huj⟩ := twist hM hp hpo h4 hQ
      have hn := jacobiSym.eq_one_or_neg_one (a := (a:ℤ)) (b := seed (B+1)) (by
        rw [Int.gcd_natCast_natCast]; exact ha.of_dvd_right hb)
      refine ⟨u*a,hu.mul_left ha,by simpa using hu1.mul h1,fun i hi hN hi' ↦ ?_⟩
      rw [Nat.cast_mul, jacobiSym.mul_left, huj _ (hall i hi hi')]
      rcases Nat.eq_or_lt_of_le hi' with rfl|hlt
      · rw [show (-1:ℤ)^(seed (B+1)).factorization p = -1 from hv.neg_one_pow]
        rw [neg_one_mul]
        rcases hn with hn|hn <;> rw [hn] at eq ⊢ <;> split_ifs at eq ⊢ <;> omega
      rw [Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ seed i from hprev i (by omega) hlt),
        pow_zero, one_mul, he i hi hN (by omega)]
    exact ⟨a,ha,h1,fun i hi hN hi' ↦ by omega⟩

/-- Prescribe the tail while splitting every positive divisor of N!. -/
theorem tail_pattern (g : ℕ → Bool) (B T N : ℕ) :
    ∃ p : ℕ, T < p ∧ p.Prime ∧ p%4 = 1 ∧
      (∀ D : ℕ, D ∣ N.factorial → jacobiSym D p = 1) ∧
      ∀ i, 4 ≤ i → N < i → i ≤ B → jacobiSym (seed i) p = if g i then -1 else 1 := by
  let M := 4 * N.factorial * ∏ i ∈ range (B+1), seed i
  have hM : M ≠ 0 := by
    unfold M
    exact mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr fun i _ ↦ by unfold seed; positivity)
  have all (i : ℕ) (_ : 4 ≤ i) (hi : i ≤ B) : seed i ∣ M :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem seed (mem_range.mpr (by omega : i < B+1))) _
  have h4 : 4 * N.factorial ∣ M := dvd_mul_right _ _
  obtain ⟨a,ha,h1,he⟩ := prescribe hM h4 g B all
  obtain ⟨p,ht,hp,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq T hM ha
  have hpQ := (hpa.of_dvd h4).trans h1
  have hp4 : p%4 = 1 := hpQ.of_dvd (dvd_mul_right 4 _)
  refine ⟨p,ht,hp,hp4,?_,fun i hi hN hi' ↦ ?_⟩
  · intro D hD
    rw [jacobiSym.mod_right' D (hp.odd_of_ne_two (by omega)),
      show p % (4*D) = 1 % (4*D) from hpQ.of_dvd (Nat.mul_dvd_mul_left _ hD),
      ←jacobiSym.mod_right' D (by decide : Odd 1),jacobiSym.one_right]
  have ho : Odd (seed i) := by
    have : 2 ∣ (2:ℕ)^i := dvd_pow_self _ (by omega)
    rw [seed,Nat.odd_iff]; omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hp4,
    congruent (hpa.of_dvd (all _ hi hi')), he _ hi hN hi']

/-- Every prescribed word on *all* exponents from 4 through B occurs at
one prime greater than an arbitrary cutoff. No band position is assumed. -/
theorem prime_pattern (g : ℕ → Bool) (B T : ℕ) :
    ∃ p : ℕ, T < p ∧ p.Prime ∧ p%4 = 1 ∧
      ∀ i, 4 ≤ i → i ≤ B → jacobiSym (seed i) p = if g i then -1 else 1 := by
  obtain ⟨p,hp,ht,h4,_,hh⟩ := tail_pattern g B T 0
  exact ⟨p,hp,ht,h4,fun i hi ↦ hh i hi (by omega)⟩

end Yamamura.Research.SeedPattern

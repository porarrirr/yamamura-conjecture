module

public import Yamamura.Research.JacobiSeparation
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum

/-! # Odd characteristic prime divisors of base-two repunits -/

@[expose] public section
namespace Yamamura.Research.CharacteristicRepunit

open Finset SignedEuclid JacobiSeparation

private abbrev K := AlgebraicClosure (ZMod 2)

private lemma bit_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    bit K (a*b) = bit K a + bit K b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [bit, CharTwo.add_self_eq_zero]

private lemma bit_prod (a : ℤ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hn : ∀ p ∈ S, f p ≠ 0) (hs : jacobiSym a (∏ p ∈ S, f p) ≠ 0) :
    bit K (jacobiSym a (∏ p ∈ S, f p)) = ∑ p ∈ S, bit K (jacobiSym a (f p)) := by
  induction S using Finset.induction_on with
  | empty => simp [bit]
  | @insert b T hb ih =>
    have h₁ := hn b (mem_insert_self _ _)
    have h₂ : ∀ p ∈ T, f p ≠ 0 := fun p hp ↦ hn p (mem_insert_of_mem hp)
    rw [prod_insert hb, jacobiSym.mul_right' _ h₁ (prod_ne_zero_iff.mpr h₂)] at hs ⊢
    obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp hs
    rw [sum_insert hb, bit_mul ((jacobiSym.trichotomy _ _).resolve_left h₃)
      ((jacobiSym.trichotomy _ _).resolve_left h₄), ih h₂ h₄]

theorem factor_bits {M : ℕ} {a : ℤ} (hM : M ≠ 0) (h : jacobiSym a M ≠ 0) :
    bit (AlgebraicClosure (ZMod 2)) (jacobiSym a M) =
    ∑ p ∈ M.primeFactors.filter (fun p => Odd (M.factorization p)),
      bit (AlgebraicClosure (ZMod 2)) (jacobiSym a p) := by
  have hm := Nat.prod_primeFactors_pow_factorization hM
  have hn (p : ℕ) (hp : p ∈ M.primeFactors) : p ^ M.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hs : jacobiSym a (∏ p ∈ M.primeFactors, p ^ M.factorization p) ≠ 0 := by rwa [← hm]
  have e := bit_prod a M.primeFactors (fun p ↦ p ^ M.factorization p) hn hs
  rw [← hm] at e
  rw [e, sum_filter]
  apply sum_congr rfl
  intro p hp
  rw [jacobiSym.pow_right]
  rcases jacobiSym.trichotomy a p with he|he|he
  · have h₁ : p ∈ M.factorization.support := by rwa [Nat.support_factorization]
    rw [he, zero_pow (Finsupp.mem_support_iff.mp h₁)]
    simp [bit]
  · simp [he,bit]
  rw [he]
  split
  next ho => rw [ho.neg_one_pow]
  next hn => rw [(Nat.not_odd_iff_even.mp hn).neg_one_pow]; simp [bit]

private lemma power {p k : ℕ} (h : orderOf (2 : ZMod p) ∣ k) :
    (2 : ZMod p)^k = 1 := by
  obtain ⟨b,rfl⟩ := h
  rw [pow_mul, pow_orderOf_eq_one, one_pow]

private lemma dvd_iff (p k : ℕ) : p ∣ 2^k-1 ↔ (2 : ZMod p)^k = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow k 2 (by decide)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

private lemma prime_info {p d : ℕ} {s : Bool} (hd : Allowed d s)
    (hp : p.Prime) (h : p ∣ modulus d s) :
    orderOf (2 : ZMod p) ∣ (if s then 2*d else d) ∧
      (s = true → ¬ orderOf (2 : ZMod p) ∣ d) := by
  cases s
  · exact ⟨orderOf_dvd_of_pow_eq_one ((dvd_iff p d).mp h), by simp⟩
  have h2 : p ≠ 2 := by
    intro he
    have h' : 2 ∣ 2^d + 1 := by rwa [he] at h
    have : 2 ∣ (2:ℕ)^d := dvd_pow_self _ (by have := hd.1; omega)
    omega
  change p ∣ 2^d+1 at h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    add_eq_zero_iff_eq_neg] at h
  refine ⟨orderOf_dvd_of_pow_eq_one ?_,fun _ he ↦ ?_⟩
  · change (2 : ZMod p)^(2*d) = 1
    rw [two_mul,pow_add,h,neg_one_mul,neg_neg]
  rw [power he] at h
  have h0 : (2 : ZMod p) = 0 := by
    rw [show (2:ZMod p) = 1+1 by norm_num, ← sub_neg_eq_add, sub_eq_zero]
    exact h
  have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)

private lemma short_of_missing {p d : ℕ} {s : Bool} (hd : Allowed d s) (hp : p.Prime)
    (h : p ∣ modulus d s) (he : orderOf (2 : ZMod p) ≠ if s then 2*d else d) :
    Short d (fun i ↦ bit K (jacobiSym (probe (2*i+1) s) p)) := by
  obtain ⟨hf,hf'⟩ := prime_info hd hp h
  let f := orderOf (2 : ZMod p)
  obtain ⟨l,hl⟩ := hf
  change (if s then 2*d else d) = f*l at hl
  obtain ⟨q,hq,hql⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by
    intro e; rw [e,mul_one] at hl; exact he hl.symm)
  obtain ⟨u,hu⟩ := hql
  rw [hu,show f*(q*u) = q*(f*u) by ring] at hl
  have hqo : Odd q := by
    apply hq.odd_of_ne_two
    intro eq
    subst q
    cases s
    · have := Nat.odd_iff.mp (hd.2.2 rfl)
      simp only [Bool.false_eq_true, ite_false] at hl
      omega
    · exact hf' rfl ⟨u,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hl⟩
  have hqd : q ∣ d := by
    cases s
    · exact ⟨f*u,hl⟩
    · exact (Nat.coprime_two_right.mpr hqo).dvd_of_dvd_mul_left ⟨f*u,hl⟩
  obtain ⟨t,ht⟩ := hqd
  have hf2 : f ∣ 2*t := by
    rw [ht] at hl
    cases s
    · have he : t = f*u := Nat.eq_of_mul_eq_mul_left hq.pos hl
      rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · change 2*(q*t) = q*(f*u) at hl
      rw [mul_left_comm] at hl
      exact ⟨u, Nat.eq_of_mul_eq_mul_left hq.pos hl⟩
  refine ⟨q,t,hq,hqo,ht,fun i ↦ ?_⟩
  apply congrArg (bit K)
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  rw [Int.cast_natCast, Int.cast_natCast, show 2*(i+t)+1 = 2*i+1+2*t by omega]
  have hpow := power (p := p) hf2
  cases s <;> simp only [probe, Bool.false_eq_true, ite_false, ite_true, Nat.cast_add,
    Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, pow_add (2 : ZMod p) (2*i+1) (2*t), hpow, mul_one]


/-- Some factor with odd valuation must have the full order. -/
theorem full_order {d : ℕ} {s : Bool} (hd : Allowed d s) :
    ∃ p : ℕ, p.Prime ∧ Odd ((modulus d s).factorization p) ∧
      orderOf (2 : ZMod p) = if s then 2*d else d := by
  by_contra! hc
  let M := modulus d s
  have hn : M ≠ 0 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by have := hd.1; omega)
    unfold M modulus; split <;> omega
  apply separation hd (M.primeFactors.filter fun p ↦ Odd (M.factorization p))
    (fun p i ↦ bit K (jacobiSym (probe (2*i+1) s) p))
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp h₁
    exact short_of_missing hd hpr hdiv (hc p hpr h₂)
  intro i
  apply factor_bits hn
  change symbol d s i ≠ 0
  rcases symbol_cases (i := i) hd with h | ⟨_,_,_,_,h⟩
  · rw [h.1]; decide
  rw [h]; split_ifs <;> decide

private lemma split_mersenne (d : ℕ) :
    2^(2*d) - 1 = (2^d - 1) * (2^d + 1 : ℕ) := by
  have hp : 1 ≤ (2:ℕ)^d := Nat.one_le_pow d 2 (by decide)
  rw [two_mul,pow_add,Nat.sub_mul,one_mul,mul_add,mul_one]
  omega

/-- The input needed for all odd cyclotomic indices, including repeated
prime factors. The exceptional index 6 is necessary since 2^6-1 = 3^2*7. -/
theorem characteristic (k : ℕ) (hk : 1 < k) (hne : k ≠ 6) :
    ∃ p : ℕ, p.Prime ∧ Odd ((2^k-1 : ℕ).factorization p) ∧
      ∀ i : ℕ, 0 < i → i < k → ¬p ∣ 2^i-1 := by
  have private_of (p : ℕ) (hp : orderOf (2 : ZMod p) = k) (i : ℕ) (hi : 0 < i)
      (hl : i < k) (he : p ∣ 2^i-1) : False := by
    have hh := orderOf_dvd_of_pow_eq_one ((dvd_iff p i).mp he)
    rw [hp] at hh
    exact (Nat.not_dvd_of_pos_of_lt hi hl) hh
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨d,hd⟩ := he
    rw [← two_mul] at hd
    subst k
    by_cases hl : d < 4
    · have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl|rfl
      · refine ⟨3, by decide, ?_, ?_⟩
        · change Odd ((3:ℕ).factorization 3)
          rw [Nat.prime_three.factorization_self]; decide
        · intro i hi hi'
          rw [show i = 1 by omega]; decide
      refine ⟨5, by decide, ?_, ?_⟩
      · change Odd ((3*5 : ℕ).factorization 5)
        rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 3),
          (show Nat.Prime 5 by decide).factorization_self]; decide
      intro i hi hi'
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    have had : Allowed d true := ⟨by omega,by omega,by simp⟩
    obtain ⟨p,hp,hv,ho⟩ := full_order had
    change orderOf (2 : ZMod p) = 2*d at ho
    have hs := private_of p ho
    refine ⟨p,hp,?_,hs⟩
    have hm : 2^d-1 ≠ (0:ℕ) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by omega)
      omega
    rw [split_mersenne, Nat.factorization_mul hm (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hs d (by omega) (by omega)), zero_add]
    exact hv
  have had : Allowed k false := ⟨by have := Nat.odd_iff.mp ho; omega,by simp,fun _ ↦ ho⟩
  obtain ⟨p,hp,hv,he⟩ := full_order had
  exact ⟨p,hp,hv,private_of p he⟩

/-- The second-band integers at all indices greater than three have private
odd valuations. There is no assumption on the prime divisors of d. -/
theorem seed_private {d : ℕ} (hd : 3 < d) :
    ∃ p : ℕ, p.Prime ∧ Odd ((3*(2^d+1) : ℕ).factorization p) ∧
      ∀ i : ℕ, 0 < i → i < d → ¬p ∣ 3*(2^i+1) := by
  obtain ⟨p,hp,hv,he⟩ := characteristic (2*d) (by omega) (by omega)
  have h3 : ¬p ∣ 3 := he 2 (by omega) (by omega)
  have hminus : 2^d-1 ≠ (0:ℕ) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by omega)
    omega
  rw [split_mersenne, Nat.factorization_mul hminus (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (he d (by omega) (by omega)), zero_add] at hv
  refine ⟨p,hp,?_,?_⟩
  · rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h3, zero_add]
    exact hv
  intro i hi hl h
  apply he (2*i) (by omega) (by omega)
  rw [split_mersenne]
  exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp h).resolve_left h3) _

end Yamamura.Research.CharacteristicRepunit

module

public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-! # Recovering an odd root from a small normalized Carmichael exponent

At every step only divisors of the current modulus are needed. We allow
extra branches, including composite bases, to simplify the weight bound.
-/

@[expose] public section
namespace Yamamura.Research.CarmichaelExceptionList

open ArithmeticFunction Finset

/-- For odd roots the parameter used by the search is integral. -/
theorem root_dvd (m : ℕ) (hm : Odd m) : m ∣ carmichael (m ^ 2) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpa
  by_cases ha : a = 0
  · simp [ha]
  have hodd : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr ((dvd_pow_self 2 ha).trans hpa))
  have hd := carmichael_dvd (show (p ^ a) ^ 2 ∣ m ^ 2 by rw [sq, sq m]; exact mul_dvd_mul hpa hpa)
  rw [← pow_mul, carmichael_pow_of_prime_ne_two _ hp hodd,
    Nat.totient_prime_pow hp (by omega)] at hd
  exact dvd_trans (Nat.pow_dvd_pow p (show a ≤ a * 2 - 1 by omega))
    (dvd_trans (dvd_mul_right _ _) hd)

/-- Extend a prefix by a prime power candidate. -/
def children (X t u : ℕ) : Finset ℕ :=
  (((t * u).divisors ×ˢ range (Nat.log 2 X)).image fun z =>
    u * (z.1 + 1) ^ (z.2 + 1)).filter fun v => v ≤ X

/-- Prefixes of length at most k. Keeping the previous level permits
a single search for all roots with at most k distinct prime factors. -/
def levels (X t : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k + 1 => levels X t k ∪ (levels X t k).biUnion (children X t)

theorem levels_mono (X t : ℕ) : Monotone (levels X t) :=
  monotone_nat_of_le_succ fun _ => by
    simp only [levels]
    exact subset_union_left

private theorem strip (p q a t u : ℕ) (hp : p.Prime) (hq : 1 < q) (hle : q ≤ p)
    (h : q - 1 ∣ t * (p ^ a * u)) : q - 1 ∣ t * u := by
  have hc : Nat.Coprime (q - 1) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (show 0 < q - 1 by omega) hd
    omega
  apply (hc.pow_right a).dvd_of_dvd_mul_right
  rwa [mul_assoc, mul_comm u]

/-- Each discarded prime power is larger in prime base than all
remaining bases, so it can be cancelled from all predecessor tests. -/
theorem reconstruct (X t : ℕ) (ht : 0 < t) (e : ℕ → ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 0 < e p)
    (hX : (∏ p ∈ s, p ^ e p) ≤ X)
    (hdiv : ∀ p ∈ s, p - 1 ∣ t * ∏ r ∈ s, r ^ e r) :
    (∏ p ∈ s, p ^ e p) ∈ levels X t s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [levels]
  | insert p s hlt ih =>
    have hpnot : p ∉ s := fun h => (lt_irrefl p) (hlt p h)
    obtain ⟨hp, he⟩ := hs p (mem_insert_self ..)
    have hsub : ∀ r ∈ s, r.Prime ∧ 0 < e r := fun r hr =>
      hs r (mem_insert_of_mem hr)
    let u := ∏ r ∈ s, r ^ e r
    have hu : 0 < u := prod_pos fun r hr => Nat.pow_pos (hsub r hr).1.pos
    rw [prod_insert hpnot] at hX hdiv ⊢
    have hpow : 0 < p ^ e p := Nat.pow_pos hp.pos
    have hxu : u ≤ X := (Nat.le_mul_of_pos_left u hpow).trans hX
    have hxp : p ^ e p ≤ X := (Nat.le_mul_of_pos_right _ hu).trans hX
    have hl : e p ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans hxp)
    have hu' : u ∈ levels X t s.card := ih hsub hxu fun r hr =>
      strip p r (e p) t u hp (hsub r hr).1.one_lt (hlt r hr).le
        (hdiv r (mem_insert_of_mem hr))
    have hp' : p - 1 ∣ t * u := strip p p (e p) t u hp hp.one_lt le_rfl
      (hdiv p (mem_insert_self ..))
    rw [card_insert_of_notMem hpnot, levels]
    refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨u, hu', ?_⟩))
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(p - 1, e p - 1), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hp', (Nat.mul_pos ht hu).ne'⟩,
       mem_range.mpr (by omega)⟩, ?_⟩, hX⟩
    change u * (p - 1 + 1) ^ (e p - 1 + 1) = p ^ e p * u
    rw [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel he, mul_comm]

/-- The list depends only on the three search limits. -/
def candidates (X Y k : ℕ) : Finset ℕ :=
  (range Y).biUnion fun i => levels X (i + 1) k

/-- No odd root with a small normalized exponent escapes the search. -/
theorem covers {m X Y k : ℕ} (hm : Odd m) (hx : m ≤ X)
    (hk : m.primeFactors.card ≤ k) (hy : carmichael (m ^ 2) ≤ Y * m) :
    m ∈ candidates X Y k := by
  have hm0 := hm.pos
  obtain ⟨t, ht⟩ := root_dvd m hm
  rw [mul_comm] at ht
  have ht0 : 0 < t := by
    have hc : 0 < carmichael (m ^ 2) :=
      Nat.pos_of_dvd_of_pos (carmichael_dvd_totient _) (Nat.totient_pos.mpr (Nat.pow_pos hm0))
    rw [ht] at hc
    exact Nat.pos_of_mul_pos_right hc
  have hty : t ≤ Y := Nat.le_of_mul_le_mul_right (ht ▸ hy) hm0
  refine mem_biUnion.mpr ⟨t - 1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel ht0]
  apply levels_mono X t hk
  have heq : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm0.ne'
  have hs : ∀ p ∈ m.primeFactors, p.Prime ∧ 0 < m.factorization p := by
    intro p hp
    obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hp, hp.factorization_pos_of_dvd hn hd⟩
  have hd : ∀ p ∈ m.primeFactors,
      p - 1 ∣ t * ∏ r ∈ m.primeFactors, r ^ m.factorization r := by
    intro p hp
    rw [heq, ← ht, ← carmichael_of_prime (hs p hp).1]
    exact carmichael_dvd ((Nat.mem_primeFactors.mp hp).2.1.trans (dvd_pow_self _ (by decide)))
  have hrec := reconstruct X t ht0 m.factorization m.primeFactors hs (heq.le.trans hx) hd
  rwa [heq] at hrec


section Count

/-- An upper bound on the weight of a union that does not require disjointness. -/
private theorem union_sum (s : Finset ℕ) (f : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (hn : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion f, w x ≤ ∑ i ∈ s, ∑ x ∈ f i, w x := by
  have he : s.biUnion f = (s.sigma f).image (fun z => z.2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      exact mem_image.mpr ⟨⟨i, x⟩, mem_sigma.mpr ⟨hi, hx⟩, rfl⟩
    · intro hx
      obtain ⟨⟨i, y⟩, hy, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨i, mem_sigma.mp hy |>.1, mem_sigma.mp hy |>.2⟩
  rw [he, sum_sigma' s f (fun _ x => w x)]
  exact sum_image_le_of_nonneg (fun x _ => hn x)

private theorem level_le {X t k u : ℕ} (hx : 1 ≤ X) (hu : u ∈ levels X t k) : u ≤ X := by
  induction k with
  | zero =>
    have he : u = 1 := by simpa [levels] using hu
    exact he.le.trans hx
  | succ k ih =>
    rw [levels, mem_union] at hu
    rcases hu with h | h
    · exact ih h
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hv).2

variable (w : ℕ → ℝ) (hn : ∀ x, 0 ≤ w x)
    (hs : ∀ u d a : ℕ, 0 < d → w (u * (d + 1) ^ (a + 1)) ≤ w u * w d)

include hn hs in
private theorem child_weight {X t u : ℕ} {B : ℝ}
    (hb : ∑ d ∈ (t * u).divisors, w d ≤ B) :
    ∑ v ∈ children X t u, w v ≤ w u * (B * (Nat.log 2 X : ℝ)) := by
  unfold children
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hn i)).trans ?_
  refine (sum_image_le_of_nonneg (fun i _ => hn i)).trans ?_
  refine (sum_le_sum (g := fun z : ℕ × ℕ => w u * w z.1)
    (fun z hz => hs u z.1 z.2 (Nat.pos_of_mem_divisors (mem_product.mp hz).1))).trans ?_
  rw [sum_product]
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  rw [mul_left_comm, mul_comm (Nat.log 2 X : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) (hn u)

include hn hs in
theorem level_weight {X t k : ℕ} (hx : 1 ≤ X) (h1 : w 1 = 1)
    {B : ℝ} (hb0 : 0 ≤ B) (hb : ∀ u ≤ X, ∑ d ∈ (t * u).divisors, w d ≤ B) :
    ∑ u ∈ levels X t k, w u ≤ (1 + B * (Nat.log 2 X : ℝ)) ^ k := by
  induction k with
  | zero => simp [levels, h1]
  | succ k ih =>
    let s := levels X t k
    let C : ℝ := B * (Nat.log 2 X : ℝ)
    have hc := mul_nonneg hb0 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X))
    have hu : ∑ x ∈ s ∪ s.biUnion (children X t), w x ≤
        ∑ x ∈ s, w x + ∑ x ∈ s.biUnion (children X t), w x := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => hn i)
    have hg : ∑ x ∈ s.biUnion (children X t), w x ≤ (∑ x ∈ s, w x) * C := by
      refine (union_sum s (children X t) w hn).trans ?_
      rw [sum_mul]
      exact sum_le_sum fun u h => child_weight w hn hs (hb u (level_le hx h))
    rw [levels, pow_succ]
    refine hu.trans ((add_le_add le_rfl hg).trans ?_)
    rw [← mul_one_add]
    exact mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one hc)

include hn hs in
/-- Take w(u) = u^(-σ) for u positive, w(0) = 0. A single divisor-sum
bound up to XY controls the number of odd roots in the search. -/
theorem count {X Y k : ℕ} (hx : 1 ≤ X) (h1 : w 1 = 1)
    {B : ℝ} (hb0 : 0 ≤ B) (hb : ∀ z ≤ Y * X, ∑ d ∈ z.divisors, w d ≤ B)
    (S : Finset ℕ) (hS : ∀ m ∈ S, Odd m ∧ m ≤ X ∧ m.primeFactors.card ≤ k ∧
      carmichael (m ^ 2) ≤ Y * m ∧ w X ≤ w m) :
    (S.card : ℝ) * w X ≤ Y * (1 + B * (Nat.log 2 X : ℝ)) ^ k := by
  have hsub : S ⊆ candidates X Y k := by
    intro m hm
    obtain ⟨ho, hmX, hmk, hmY, _⟩ := hS m hm
    exact covers ho hmX hmk hmY
  calc
    _ = ∑ _ ∈ S, w X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S, w m := sum_le_sum fun m hm => (hS m hm).2.2.2.2
    _ ≤ ∑ m ∈ candidates X Y k, w m :=
      sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hn m)
    _ ≤ ∑ i ∈ range Y, ∑ m ∈ levels X (i + 1) k, w m :=
      union_sum _ _ w hn
    _ ≤ ∑ _ ∈ range Y, (1 + B * (Nat.log 2 X : ℝ)) ^ k := by
      refine sum_le_sum fun i hi => level_weight w hn hs hx h1 hb0 fun u hu =>
        hb _ (Nat.mul_le_mul (show i + 1 ≤ Y from mem_range.mp hi) hu)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end Count
end Yamamura.Research.CarmichaelExceptionList

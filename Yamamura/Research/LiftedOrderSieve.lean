module

public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring

/-! # A finite prime bound for a union of residue classes

The error input concerns counts of *integers* in progressions. In particular it
allows a discrepancy estimate for exact-order classes to be used before sieving
for primes. No distribution assumption on the primes themselves is made.
-/

public section
namespace Yamamura.Research.LiftedOrderSieve

open Finset

noncomputable section

variable {p q f : ℕ}

private theorem order_dvd (hp : 1 < p) (j i : ℕ) :
    orderOf (p : ZMod j) ∣ i ↔ j ∣ p^i - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod j),
    ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))]

private theorem positive_order (hq : q.Prime) (hp : 1 < p) (hc : p.Coprime q)
    (hf : f = orderOf (p : ZMod q)) : 0 < f := by
  have hf1 : f ∣ q-1 := by
    have h := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hq] at h
    rw [hf, order_dvd hp]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp h.symm
  exact Nat.pos_of_dvd_of_pos hf1 (Nat.sub_pos_of_lt hq.one_lt)

/-- An odd prime power of arbitrary exponent, with the depth measured at
the order modulo the prime. In particular the order stays fixed up to
that depth and gains a factor of q at each subsequent step. -/
theorem order_at_power (hq : q.Prime) (ho : Odd q) (hp : 1 < p) (hc : p.Coprime q)
    (hf : f = orderOf (p : ZMod q)) {j : ℕ} (hj : 0 < j) :
    orderOf (p : ZMod (q^j)) = f * q^(j - (p^f - 1).factorization q) := by
  have hf0 := positive_order hq hp hc hf
  have hfq : q ∣ p^f - 1 := (order_dvd hp q f).mp (by rw [hf])
  have hnp := hq.coprime_iff_not_dvd.mp (hc.symm.pow_right f)
  have hqj : q ∣ q^j := dvd_pow_self q hj.ne'
  have he (i : ℕ) :
      orderOf (p : ZMod (q^j)) ∣ i ↔ f * q^(j - (p^f - 1).factorization q) ∣ i := by
    rw [order_dvd hp]
    by_cases hi : f ∣ i
    · obtain ⟨k, rfl⟩ := hi
      by_cases hk : k = 0
      · simp [hk]
      have h0 : p^(f*k)-1 ≠ 0 :=
        Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (mul_ne_zero hf0.ne' hk) hp)
      have : Fact q.Prime := ⟨hq⟩
      have heq : (p^(f*k)-1).factorization q =
          (p^f-1).factorization q + k.factorization q := by
        have hl := Nat.multiplicity_pow_sub_pow ho (Nat.one_lt_pow hf0.ne' hp) hfq hnp hk
        rw [one_pow] at hl
        rw [pow_mul, Nat.factorization_def _ hq, Nat.factorization_def (p^f-1) hq,
          Nat.factorization_def k hq]
        exact hl
      rw [hq.pow_dvd_iff_le_factorization h0, heq, Nat.mul_dvd_mul_iff_left hf0,
        hq.pow_dvd_iff_le_factorization hk]
      omega
    · exact iff_of_false (fun h => hi (hf.symm ▸ (order_dvd hp q i).mpr (hqj.trans h)))
        (fun h => hi ((dvd_mul_right _ _).trans h))
  exact Nat.dvd_antisymm ((he _).mpr (dvd_refl _)) ((he _).mp (dvd_refl _))

/-- At the last constant-order level below the degree, the weighted size
cut is exactly a cutoff on representatives at that level. -/
theorem reduce_cut (hq : q.Prime) (ho : Odd q) (hp : 1 < p) (hc : p.Coprime q)
    (hf : f = orderOf (p : ZMod q)) {b : ℕ} (hb : 0 < b) (K : ℕ) :
    ∃ j : ℕ, 0 < j ∧ j = min b ((p^f - 1).factorization q) ∧
      orderOf (p : ZMod (q^j)) = f ∧
      (p * orderOf (p : ZMod (q^b)) ≤ K * q^b ↔ p * f ≤ K * q^j) := by
  let w := (p^f - 1).factorization q
  have hw : 0 < w := by
    have hd := (order_dvd hp q f).mp (by rw [hf])
    have hf0 := positive_order hq hp hc hf
    exact (hq.dvd_iff_one_le_factorization
      (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hf0.ne' hp))).mp hd
  have hj := lt_min hb hw
  refine ⟨min b w, hj, rfl, ?_, ?_⟩
  · rw [order_at_power hq ho hp hc hf hj, Nat.sub_eq_zero_of_le (min_le_right _ w),
      pow_zero, mul_one]
  · rw [order_at_power hq ho hp hc hf hb]
    have he : q^b = q^(min b w) * q^(b-w) := by rw [← pow_add, show min b w + (b-w) = b by omega]
    rw [he, ← mul_assoc, ← mul_assoc, Nat.mul_le_mul_right_iff (Nat.pow_pos hq.pos)]

/-- A *single* cut at the top also deletes the corresponding small
coordinates at every lower conductor. There is no union cost in the
number of lower conductors considered. -/
theorem cut_at_top (hq : q.Prime) (ho : Odd q) (hp : 1 < p) (hc : p.Coprime q)
    {i b K : ℕ} (hi : 0 < i) (hib : i ≤ b)
    (h : p * orderOf (p : ZMod (q^i)) ≤ K * q^i) :
    p * orderOf (p : ZMod (q^b)) ≤ K * q^b := by
  let f := orderOf (p : ZMod q)
  let w := (p^f - 1).factorization q
  obtain ⟨s, _, hs, _, hc₁⟩ := reduce_cut hq ho hp hc (f := f) rfl hi K
  obtain ⟨t, _, ht, _, hc₂⟩ := reduce_cut hq ho hp hc (f := f) rfl (hi.trans_le hib) K
  have hst : s ≤ t := hs.trans_le ((min_le_min_right w hib).trans_eq ht.symm)
  exact hc₂.mpr ((hc₁.mp h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos hst)))

/-- Count the multiples before sieving. -/
def multiples (A : Finset ℕ) (t : ℕ) : ℝ := ((A.filter (t ∣ ·)).card : ℝ)

private theorem expand (A D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ A, (∑ d ∈ D, if d ∣ x then w d else 0)^2) =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * multiples A (d.lcm e) := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [multiples, ← sum_boole, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hd : d ∣ x <;> by_cases he : e ∣ x <;>
    simp [Nat.lcm_dvd_iff, hd, he]

private theorem prime_weight (D : Finset ℕ) (w : ℕ → ℝ) {z p : ℕ}
    (h1 : 1 ∈ D) (hw : w 1 = 1) (hz : ∀ d ∈ D, d ≤ z)
    (hp : p.Prime) (hlarge : z < p) :
    (∑ d ∈ D, if d ∣ p then w d else 0) = 1 := by
  have he : ∀ d ∈ D, d ∣ p ↔ d = 1 := by
    intro d hd
    rw [Nat.dvd_prime hp, or_iff_left ((hz d hd).trans_lt hlarge).ne]
  calc
    _ = ∑ d ∈ D, if d = 1 then w d else 0 :=
      sum_congr rfl fun d hd => by simp only [he d hd]
    _ = 1 := by simp [h1, hw]

/-- Upper sieve on any finite support. Only lcms of actual weight indices
need discrepancy bounds, and the weights may have either sign. -/
theorem prime_bound (A D : Finset ℕ) (w : ℕ → ℝ) {z : ℕ} {X E : ℝ}
    (h1 : 1 ∈ D) (hw : w 1 = 1) (hz : ∀ d ∈ D, d ≤ z)
    (herr : ∀ d ∈ D, ∀ e ∈ D,
      |multiples A (d.lcm e) - X / ↑(d.lcm e)| ≤ E) :
    ((A.filter (fun p => p.Prime ∧ z < p)).card : ℝ) ≤
      X * (∑ d ∈ D, ∑ e ∈ D, w d * w e / ↑(d.lcm e)) +
        E * (∑ d ∈ D, |w d|)^2 := by
  calc
    _ ≤ ∑ x ∈ A, (∑ d ∈ D, if d ∣ x then w d else 0)^2 := by
      rw [← sum_boole]
      refine sum_le_sum fun p _ => ?_
      split
      · rename_i h
        rw [prime_weight D w h1 hw hz h.1 h.2, one_pow]
      · exact sq_nonneg _
    _ = _ := expand A D w
    _ ≤ _ := by
      simp_rw [sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
      have h := mul_le_mul_of_nonneg_left (herr d hd e he) (abs_nonneg (w d * w e))
      rw [← abs_mul] at h
      have h' := (le_abs_self _).trans h
      rw [abs_mul (w d) (w e)] at h'
      calc
        _ = X * (w d * w e / ↑(d.lcm e)) +
            w d * w e * (multiples A (d.lcm e) - X / ↑(d.lcm e)) := by ring
        _ ≤ _ := add_le_add le_rfl (h'.trans_eq (mul_comm _ E))

/-- Integers in a single order class up to a given cutoff. -/
def layer (N f T : ℕ) : Finset ℕ :=
  (Icc 1 T).filter fun x => orderOf (x : ZMod N) = f

/-- Restricting to multiples is exactly an interval count for a dilated
order class. The equality also covers an empty interval. -/
theorem multiples_layer (N f T t : ℕ) (ht : 0 < t) :
    multiples (layer N f T) t =
      (((Icc 1 (T/t)).filter fun k => orderOf ((k*t : ℕ) : ZMod N) = f).card : ℝ) := by
  unfold multiples
  congr 1
  symm
  refine card_bij (fun k _ => k*t) ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.mul_pos hk.1.1 ht, (Nat.le_div_iff_mul_le ht).mp hk.1.2⟩, hk.2⟩,
      dvd_mul_left _ _⟩
  · intro k _ l _ h
    exact Nat.eq_of_mul_eq_mul_right ht h
  · intro x hx
    simp only [layer, mem_filter, mem_Icc] at hx
    have he : x/t*t = x := Nat.div_mul_cancel hx.2
    refine ⟨x/t, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, he⟩
    · exact Nat.div_pos (Nat.le_of_dvd hx.1.1.1 hx.2) ht
    · exact Nat.div_le_div_right hx.1.1.2
    · rw [he]
      exact hx.1.2

/-- Turn discrepancy on dilated intervals into the upper prime bound
at one lift level. Only the weight normalization and two budgets remain. -/
theorem layer_bound (N f T : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) {z : ℕ} {X E G : ℝ}
    (h1 : 1 ∈ D) (hw : w 1 = 1) (hz : ∀ d ∈ D, 1 ≤ d ∧ d ≤ z)
    (hmain : (∑ d ∈ D, ∑ e ∈ D, w d * w e / ↑(d.lcm e)) = 1 / G)
    (hl1 : (∑ d ∈ D, |w d|) ≤ (z : ℝ)^2) (hE : 0 ≤ E)
    (herr : ∀ t : ℕ, 0 < t → t ≤ z^2 → t.Coprime N →
      |(((Icc 1 (T/t)).filter fun k => orderOf ((k*t : ℕ) : ZMod N) = f).card : ℝ)
        - X / ↑t| ≤ E)
    (hcop : ∀ d ∈ D, d.Coprime N) :
    (((layer N f T).filter (fun p => p.Prime ∧ z < p)).card : ℝ) ≤
      X / G + E * (z : ℝ)^4 := by
  have h := prime_bound (layer N f T) D w (X := X) (E := E) h1 hw
    (fun d hd => (hz d hd).2) (by
      intro d hd e he
      have ht := Nat.lcm_pos (hz d hd).1 (hz e he).1
      rw [multiples_layer _ _ _ _ ht]
      apply herr _ ht
      · exact (Nat.lcm_le_mul (hz d hd).1 (hz e he).1).trans (by rw [sq]; exact Nat.mul_le_mul (hz d hd).2 (hz e he).2)
      · exact ((hcop d hd).mul_left (hcop e he)).coprime_dvd_left (Nat.lcm_dvd_mul _ _))
  rw [hmain, ← mul_div_assoc, mul_one] at h
  apply h.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hE)
  rw [show 4 = 2*2 by decide, pow_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => abs_nonneg (w i)) hl1 2

/-- A pointwise prime count at any odd prime power. The analytic input is
only a uniform progression error on integers at the individual levels.
For odd order one takes F to be the divisors of the odd part of q - 1. -/
theorem lifted_prime_bound (hq : q.Prime) (ho : Odd q) {b : ℕ} (hb : 0 < b)
    (K : ℕ) (A F D : Finset ℕ) (w : ℕ → ℝ) {z : ℕ} {X : ℕ → ℕ → ℝ} {E G : ℝ}
    (hA : ∀ p ∈ A, p.Prime ∧ z < p ∧ p.Coprime q ∧ orderOf (p : ZMod q) ∈ F ∧
      p * orderOf (p : ZMod (q^b)) ≤ K * q^b)
    (h1 : 1 ∈ D) (hw : w 1 = 1) (hz : ∀ d ∈ D, 1 ≤ d ∧ d ≤ z)
    (hmain : (∑ d ∈ D, ∑ e ∈ D, w d * w e / ↑(d.lcm e)) = 1 / G)
    (hl1 : (∑ d ∈ D, |w d|) ≤ (z : ℝ)^2) (hE : 0 ≤ E)
    (herr : ∀ j ∈ Icc 1 b, ∀ f ∈ F, ∀ t : ℕ, 0 < t → t ≤ z^2 → t.Coprime (q^j) →
      |(((Icc 1 (K*q^j/f/t)).filter fun k =>
        orderOf ((k*t : ℕ) : ZMod (q^j)) = f).card : ℝ) - X j f / ↑t| ≤ E)
    (hcop : ∀ d ∈ D, d.Coprime q) :
    (A.card : ℝ) ≤ ∑ j ∈ Icc 1 b, ∑ f ∈ F, (X j f / G + E * (z : ℝ)^4) := by
  let B (u : ℕ × ℕ) :=
    (layer (q^u.1) u.2 (K*q^u.1/u.2)).filter (fun p => p.Prime ∧ z < p)
  have hsub : A ⊆ ((Icc 1 b) ×ˢ F).biUnion B := by
    intro p h
    obtain ⟨hp, hz', hc, hF, hK⟩ := hA p h
    let f := orderOf (p : ZMod q)
    obtain ⟨j, hj, he, hfj, hiff⟩ := reduce_cut hq ho hp.one_lt hc (f := f) rfl hb K
    have hle : j ≤ b := he.trans_le (min_le_left _ _)
    have hpos := positive_order hq hp.one_lt hc (f := f) rfl
    refine mem_biUnion.mpr ⟨(j,f), mem_product.mpr ⟨mem_Icc.mpr ⟨hj, hle⟩, hF⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hp.pos, (Nat.le_div_iff_mul_le hpos).mpr (hiff.mp hK)⟩, hfj⟩, hp, hz'⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  rw [sum_product] at hcard
  apply (Nat.cast_le.mpr hcard : (A.card : ℝ) ≤ _).trans
  simp only [Nat.cast_sum]
  refine sum_le_sum fun j hj => sum_le_sum fun f hf => ?_
  exact layer_bound (q^j) f (K*q^j/f) D w h1 hw hz hmain hl1 hE
    (herr j hj f hf) (fun d hd => (hcop d hd).pow_right _)

/-- A finite product bound for mixed conductors. Here M i is the i-th
prime power in m, F i the order modulo that prime, and B i the extra
prime power in the order at the squared modulus. Later B's are coprime
to F i. The integer t is the part left in the global order after
dividing by the product of all the B's. -/
theorem mixed_order_bound {k t : ℕ} (M F B : ℕ → ℕ)
    (ht : 0 < t) (hpos : ∀ i < k, 0 < B i)
    (hf : ∀ i < k, F i ≤ M i) (hsize : ∀ i < k, F i * B i ≤ M i ^ 2)
    (hc : ∀ i < k, ∀ u < k, i ≤ u → (F i).Coprime (B u))
    (hd : ∀ i < k, F i ∣ t * ∏ u ∈ range k, B u) :
    (∏ i ∈ range k, M i) * (∏ i ∈ range k, F i)^(2^k - 1) ≤
      (t * ∏ i ∈ range k, M i)^(2^k - 1) := by
  let P (i : ℕ) := ∏ u ∈ range i, M u
  let H := ∏ i ∈ range k, F i
  have step (i : ℕ) (hi : i < k) : P (i+1) * H ≤ t * P k * (P i)^2 := by
    have hsub : range i ⊆ range k := range_mono hi.le
    have hcop : (F i).Coprime (∏ u ∈ range k \ range i, B u) := by
      apply Nat.Coprime.prod_right
      intro u hu
      simp only [mem_sdiff, mem_range, not_lt] at hu
      exact hc i hi u hu.1 hu.2
    have hd' : F i ∣ t * ∏ u ∈ range i, B u := by
      apply hcop.dvd_of_dvd_mul_right
      rw [mul_assoc, mul_comm (∏ u ∈ range i, B u), prod_sdiff hsub]
      exact hd i hi
    have hp : 0 < ∏ u ∈ range i, B u :=
      prod_pos fun u hu => hpos u ((mem_range.mp hu).trans hi)
    have hsum : (∏ u ∈ range i, F u) * F i ≤ t * (P i)^2 := by
      calc
        _ ≤ (∏ u ∈ range i, F u) * (t * ∏ u ∈ range i, B u) :=
          Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos ht hp) hd')
        _ = t * ∏ u ∈ range i, F u * B u := by rw [prod_mul_distrib]; ring
        _ ≤ t * ∏ u ∈ range i, M u ^ 2 :=
          Nat.mul_le_mul_left _ (prod_le_prod fun u hu => hsize u ((mem_range.mp hu).trans hi))
        _ = _ := by rw [prod_pow]
    have hsub' : range (i+1) ⊆ range k := range_mono hi
    have htail : (∏ u ∈ range k \ range (i+1), F u) ≤ ∏ u ∈ range k \ range (i+1), M u :=
      prod_le_prod fun u hu => hf u (mem_range.mp (mem_sdiff.mp hu).1)
    have hle := Nat.mul_le_mul_left (P (i+1)) (Nat.mul_le_mul htail hsum)
    rw [← prod_range_succ, prod_sdiff hsub'] at hle
    apply hle.trans_eq
    change _ = t * (∏ u ∈ range k, M u) * (P i)^2
    rw [← prod_sdiff (f := M) hsub']
    change P (i+1) * _ = t * (_ * P (i+1)) * (P i)^2
    ring
  have aux (i : ℕ) (hi : i ≤ k) :
      P i * H^(2^i - 1) ≤ (t * P k)^(2^i - 1) := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      have hp : 0 < 2^i := Nat.pow_pos (by decide)
      have he : 2^(i+1) - 1 = 1 + (2^i - 1)*2 := by rw [pow_succ]; omega
      rw [he, pow_add, pow_one, pow_mul, pow_add, pow_one, pow_mul]
      calc
        _ = P (i+1) * H * (H^(2^i - 1))^2 := by ring
        _ ≤ t * P k * (P i)^2 * (H^(2^i - 1))^2 :=
          Nat.mul_le_mul_right _ (step i hi)
        _ = t * P k * (P i * H^(2^i - 1))^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ih (by omega)) 2)
  exact aux k le_rfl

end
end Yamamura.Research.LiftedOrderSieve

module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Distinct triples under a common multiplier and two-step paths
See research/strategies/upper-projective-triples.md for the application. -/

@[expose] public section
namespace Yamamura.Research.UpperProjectiveTriples

open Finset

variable {V : Type*}

private theorem cubic (s : Finset V) (r : V → ℕ) :
    (∑ x ∈ s, r x)^3 ≤ s.card^2 * ∑ x ∈ s, r x^3 := by
  have hs : (∑ x ∈ s, r x)^2 ≤ s.card * ∑ x ∈ s, r x^2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := r)
  have ht : (∑ x ∈ s, r x^2)^2 ≤ (∑ x ∈ s, r x) * ∑ x ∈ s, r x^3 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun i _ => by exact le_of_eq (by ring))
  by_cases h : (∑ x ∈ s, r x) = 0
  · simp [h]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  calc
    _ = ((∑ x ∈ s, r x)^2)^2 := by ring
    _ ≤ (s.card * ∑ x ∈ s, r x^2)^2 := Nat.pow_le_pow_left hs 2
    _ = s.card^2 * (∑ x ∈ s, r x^2)^2 := mul_pow _ _ _
    _ ≤ _ := (Nat.mul_le_mul_left _ ht).trans (le_of_eq (by ring))

/-- Number of vertices mapped back into the given set. -/
def hits {G : Type*} [Group G] [DecidableEq G] (P : Finset G) (x : G) : ℕ :=
  (P.filter fun u => x * u ∈ P).card

theorem sum_hits {G : Type*} [Group G] [Fintype G] [DecidableEq G] (P : Finset G) :
    ∑ x, hits P x = P.card^2 := by
  simp only [hits, card_filter]
  rw [sum_comm]
  have hr (u : G) : (∑ x : G, if x * u ∈ P then 1 else 0 : ℕ) = P.card := by
    refine (Fintype.sum_equiv (Equiv.mulRight u) _ (fun y => if y ∈ P then 1 else 0)
      (fun _ => rfl)).trans ?_
    simp
  simp [hr, sq]

/-- Delete the identity and count only ordered triples of distinct vertices.
The small case is retained as an explicit alternative. -/
theorem triple_lower {G : Type*} [Group G] [Fintype G] [DecidableEq G] (P : Finset G)
    (hsize : 2 * (P.card + 2 * Fintype.card G) ≤ P.card^2) :
    P.card^6 ≤ 8 * (Fintype.card G)^2 *
      ∑ x ∈ univ.erase (1 : G), hits P x * (hits P x - 1) * (hits P x - 2) := by
  let s := univ.erase (1 : G)
  have hcard : s.card ≤ Fintype.card G := by simp [s]
  have hsum : (∑ x ∈ s, hits P x) + P.card = P.card^2 := by
    have h := Finset.sum_erase_add univ (hits P) (mem_univ (1 : G))
    rw [sum_hits] at h
    have h1 : hits P 1 = P.card := by simp [hits]
    rw [h1] at h
    exact h
  have hsum' : ∑ x ∈ s, hits P x ≤ ∑ x ∈ s, ((hits P x - 2) + 2) :=
    sum_le_sum fun x _ => by omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum'
  have hlow : P.card^2 ≤ 2 * ∑ x ∈ s, (hits P x - 2) := by omega
  calc
    P.card^6 = (P.card^2)^3 := by ring
    _ ≤ (2 * ∑ x ∈ s, (hits P x - 2))^3 := Nat.pow_le_pow_left hlow 3
    _ = 8 * (∑ x ∈ s, (hits P x - 2))^3 := mul_pow _ _ _
    _ ≤ 8 * (s.card^2 * ∑ x ∈ s, (hits P x - 2)^3) :=
      Nat.mul_le_mul_left _ (cubic s (fun x => hits P x - 2))
    _ ≤ _ := by
      rw [← mul_assoc]
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 2))
      apply sum_le_sum
      intro i _
      rw [pow_succ, sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))

/-- The entries of e can be edge counts. A uniform bound per starting
vertex for two consecutive edges controls the square of the total. -/
theorem path_bound (s : Finset V) (e : V → V → ℕ) (L : ℕ)
    (hs : ∀ x y, e x y = e y x)
    (h : ∀ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, e x y * e y z ≤ L) :
    (∑ x ∈ s, ∑ y ∈ s, e x y)^2 ≤ s.card^2 * L := by
  have he : (∑ y ∈ s, (∑ z ∈ s, e y z)^2) =
      ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, e x y * e y z := by
    rw [sum_comm (s := s) (t := s) (f := fun x y => ∑ z ∈ s, e x y * e y z)]
    apply sum_congr rfl
    intro y _
    rw [sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, hs y x]
  have hc := sq_sum_le_card_mul_sum_sq (s := s) (f := fun x => ∑ y ∈ s, e x y)
  rw [he, Nat.cast_id] at hc
  have hu := Finset.sum_le_sum h
  rw [sum_const, smul_eq_mul] at hu
  exact hc.trans (by rw [sq s.card, mul_assoc]; exact Nat.mul_le_mul_left _ hu)

private def boxIndex (B g x y : ℕ) : ℕ := x * B^2 / (y*g)

private theorem box_lt {B g x y x' y' : ℕ} (hg : 0 < g) (hy : 0 < y) (hy' : 0 < y')
    (hb : y ≤ B) (hb' : y' ≤ B) (h : x*y'+g ≤ x'*y) :
    boxIndex B g x y < boxIndex B g x' y' := by
  let b := boxIndex B g x y
  have hb₁ : b * (y*g) ≤ x * B^2 := Nat.div_mul_le_self _ _
  have hb₂ : y*y' ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul hb hb'
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hy' hg)).mpr
  apply Nat.le_of_mul_le_mul_right _ hy
  calc
    (b+1)*(y'*g)*y = b*(y*g)*y' + g*(y*y') := by ring
    _ ≤ x*B^2*y' + g*B^2 := Nat.add_le_add (Nat.mul_le_mul_right _ hb₁)
        (Nat.mul_le_mul_left _ hb₂)
    _ = (x*y'+g)*B^2 := by ring
    _ ≤ x'*y*B^2 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-- Count rational directions of bounded slope and denominator using an
integer determinant gap. Applied with g = Q * height in a plane,
or with g equal to a prime for the ratio of the two endpoints. -/
theorem direction_count (s : Finset V) (x y : V → ℕ) {B g C : ℕ}
    (hg : 0 < g) (hb : ∀ i ∈ s, 0 < y i ∧ y i ≤ B ∧ x i ≤ C * y i)
    (hsep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
      x i*y k + g ≤ x k*y i ∨ x k*y i + g ≤ x i*y k) :
    s.card ≤ C * B^2 / g + 1 := by
  let idx i := boxIndex B g (x i) (y i)
  have hm : Set.MapsTo idx ↑s ↑(Finset.range (C*B^2 / g + 1)) := by
    intro i hi
    obtain ⟨hy, _, hx⟩ := hb i hi
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    apply (Nat.le_div_iff_mul_le hg).mpr
    apply Nat.le_of_mul_le_mul_right _ hy
    calc
      idx i * g * y i = idx i * (y i*g) := by ring
      _ ≤ x i * B^2 := Nat.div_mul_le_self _ _
      _ ≤ C * y i * B^2 := Nat.mul_le_mul_right _ hx
      _ = _ := by ring
  have hi : Set.InjOn idx ↑s := by
    intro i hi k hk he
    obtain ⟨hyi, hbi, _⟩ := hb i hi
    obtain ⟨hyk, hbk, _⟩ := hb k hk
    by_contra hn
    rcases hsep i hi k hk hn with h | h
    · exact (box_lt hg hyi hyk hbi hbk h).ne he
    · exact (box_lt hg hyk hyi hbk hbi h).ne he.symm
  simpa using Finset.card_le_card_of_injOn idx hm hi

/-- At rank two the gap is the product of the modulus and the height.
This gives an integral bound for all extra multipliers. -/
theorem plane_excess (s : Finset V) (x y : V → ℕ) {U Q h : ℕ}
    (hg : 0 < Q*h) (hb : ∀ i ∈ s, 0 < y i ∧ y i ≤ 2*U ∧ x i ≤ 2 * y i)
    (hsep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
      x i*y k + Q*h ≤ x k*y i ∨ x k*y i + Q*h ≤ x i*y k) :
    (s.card-1) * (Q*h) ≤ 8 * U^2 := by
  have he := direction_count s x y hg hb hsep
  apply (Nat.le_div_iff_mul_le hg).mp
  rw [show 8 * U^2 = 2 * (2*U)^2 by ring]
  exact Nat.sub_le_iff_le_add.mpr he

/-- Full-rank triples give a fourth-power bound. The grouped plane
estimate instead gives a fifteenth-power bound. No asymptotics enter. -/
theorem exponent {M f U Q E C K : ℕ}
    (hm : 0 < M) (hq : 0 < Q) (hf : M ≤ f) (hu : f*U ≤ Q)
    (hl : M^6 ≤ 8 * f^2 * E)
    (h : Q^2 * E ≤ C * M^3 * U^3 ∨ (Q * E)^4 ≤ K * U^8 * M^9) :
    M^4 ≤ 8 * C * Q ∨ M^15 ≤ 8^4 * K * Q^4 := by
  rcases h with h | h
  · left
    apply Nat.le_of_mul_le_mul_left _ (show 0 < M^3 * Q^2 by positivity)
    calc
      _ = (M * Q^2) * M^6 := by ring
      _ ≤ (M * Q^2) * (8 * f^2 * E) := Nat.mul_le_mul_left _ hl
      _ = (8 * M * f^2) * (Q^2 * E) := by ring
      _ ≤ (8 * f * f^2) * (C * M^3 * U^3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)) h
      _ = 8 * C * M^3 * (f*U)^3 := by ring
      _ ≤ 8 * C * M^3 * Q^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)
      _ = _ := by ring
  · right
    apply Nat.le_of_mul_le_mul_left _ (show 0 < M^9 * Q^4 by positivity)
    calc
      _ = Q^4 * (M^6)^4 := by ring
      _ ≤ Q^4 * (8*f^2*E)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 4)
      _ = 8^4 * f^8 * (Q*E)^4 := by ring
      _ ≤ 8^4 * f^8 * (K * U^8 * M^9) := Nat.mul_le_mul_left _ h
      _ = 8^4 * K * M^9 * (f*U)^8 := by ring
      _ ≤ 8^4 * K * M^9 * Q^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 8)
      _ = _ := by ring

/-- Explicit reduction for a finite subgroup. The geometric bounds are
hypotheses on the count of extra multipliers, with the identity removed. -/
theorem subgroup_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G] (P : Finset G)
    {U Q C K : ℕ} (hq : 0 < Q) (hu : Fintype.card G * U ≤ Q)
    (h : let E := ∑ x ∈ univ.erase (1 : G), hits P x * (hits P x - 1) * (hits P x - 2)
         Q^2 * E ≤ C * P.card^3 * U^3 ∨ (Q * E)^4 ≤ K * U^8 * P.card^9) :
    P.card^2 ≤ 6 * Fintype.card G ∨ P.card^4 ≤ 8 * C * Q ∨
      P.card^15 ≤ 8^4 * K * Q^4 := by
  have hf := Finset.card_le_univ P
  by_cases hsize : 2 * (P.card + 2 * Fintype.card G) ≤ P.card^2
  · right
    have hm : 0 < P.card := by
      have := Fintype.card_pos (α := G)
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at hsize
      omega
    exact exponent hm hq hf hu (triple_lower P hsize) h
  left
  omega


/-- Label each directed edge by one allowed small ratio. Two labels
recover a walk from its start. Group their pairs by an arbitrary
compression (in the application, multiply numerators and denominators).
Only codes with an endpoint in the vertex set need to be counted. -/
theorem compressed_paths {G A B : Type*} [Group G] [DecidableEq B]
    (s : Finset G) (labels : Finset A) (value : A → G)
    (adj : G → G → Prop) [DecidableRel adj] (label : G → G → A)
    (code : A × A → B) (codes : G → Finset B) {D N : ℕ}
    (hs : ∀ x y, adj x y ↔ adj y x)
    (he : ∀ x ∈ s, ∀ y ∈ s, adj x y → label x y ∈ labels ∧ value (label x y) * x = y)
    (hm : ∀ x ∈ s, ∀ p ∈ labels ×ˢ labels,
      value p.2 * (value p.1 * x) ∈ s → code p ∈ codes x)
    (hd : ∀ c, ((labels ×ˢ labels).filter fun p => code p = c).card ≤ D)
    (hn : ∀ x ∈ s, (codes x).card ≤ N) :
    (∑ x ∈ s, (s.filter fun y => adj x y).card)^2 ≤ s.card^2 * (D * N) := by
  classical
  simp only [card_filter]
  refine path_bound s (fun x y => if adj x y then 1 else 0) (D*N)
    (fun x y => by simp only [hs x y]) ?_
  intro x hx
  let paths := (s ×ˢ s).filter fun p => adj x p.1 ∧ adj p.1 p.2
  let pairs := (labels ×ˢ labels).filter fun p => value p.2 * (value p.1 * x) ∈ s
  let liftPair (p : G × G) := (label x p.1, label p.1 p.2)
  let recover (p : A × A) := (value p.1 * x, value p.2 * (value p.1 * x))
  have hl (p : G × G) (hp : p ∈ paths) : liftPair p ∈ pairs ∧ recover (liftPair p) = p := by
    obtain ⟨⟨hy, hz⟩, hxy, hyz⟩ := (show (p.1 ∈ s ∧ p.2 ∈ s) ∧
      adj x p.1 ∧ adj p.1 p.2 by simpa only [paths, mem_filter, mem_product] using hp)
    obtain ⟨ha, ha'⟩ := he x hx _ hy hxy
    obtain ⟨hb, hb'⟩ := he _ hy _ hz hyz
    simp [liftPair, pairs, recover, ha, ha', hb, hb', hz]
  have hp : paths.card ≤ pairs.card :=
    card_le_card_of_injOn liftPair (fun p h => (hl p h).1) (fun p h q k heq =>
      (hl p h).2.symm.trans ((congrArg recover heq).trans (hl q k).2))
  have hc : pairs.card ≤ D * (codes x).card := by
    refine card_le_mul_card_image_of_maps_to (f := code) (fun p h =>
      hm x hx p (mem_filter.mp h).1 (mem_filter.mp h).2) D ?_
    intro c _
    apply le_trans _ (hd c)
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hcalc : paths.card = ∑ y ∈ s, ∑ z ∈ s,
      (if adj x y then 1 else 0 : ℕ) * (if adj y z then 1 else 0 : ℕ) := by
    simp only [paths, card_filter, sum_product]
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro z hz
    by_cases h : adj x y <;> simp [h]
  rw [← hcalc]
  exact hp.trans (hc.trans (Nat.mul_le_mul_left _ (hn x hx)))

end Yamamura.Research.UpperProjectiveTriples

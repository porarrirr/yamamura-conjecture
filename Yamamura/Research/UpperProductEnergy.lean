module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of two primes in a short interval

The only character input in the final estimate concerns ordinary unweighted
intervals at the individual primes. The prime product set is arbitrary.
-/

@[expose] public section
namespace Yamamura.Research.UpperProductEnergy

open Finset
open scoped ComplexConjugate
noncomputable section

/-- Count triples `(a,s,t)` with `st = Qa mod l`. -/
def triples (P : Finset ℕ) (l Q D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 1 D) ×ˢ (P ×ˢ P)).filter fun v =>
    (Q : ZMod l) * v.1 = (v.2.1 : ZMod l) * v.2.2

/-- A finite, uniform bound. No assumption about zeros of L-functions is built in. -/
def ShortSum (l D B : ℕ) : Prop :=
  ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 → ‖∑ a ∈ Icc 1 D, χ a‖ ≤ (B : ℝ)

section Fourier

variable {l : ℕ} [Fact l.Prime]

private lemma orthogonal (x y : ZMod l) :
    ∑ χ : DirichletCharacter ℂ l, conj (χ x) * χ y =
      if x = y ∧ IsUnit x then (l.totient : ℂ) else 0 := by
  by_cases hx : IsUnit x
  · simp only [hx, and_true]
    have h (χ : DirichletCharacter ℂ l) : conj (χ x) = χ x⁻¹ :=
      (MulChar.star_apply' χ x).trans (MulChar.inv_apply' χ x)
    simp_rw [h]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y
  · simp only [hx, and_false, ite_false, MulChar.map_nonunit _ hx, map_zero, zero_mul, sum_const_zero]

/-- A prime equal to the modulus contributes zero. -/
theorem parseval (P : Finset ℕ) (hP : Set.InjOn (fun x : ℕ => (x : ZMod l)) ↑P) :
    ∑ χ : DirichletCharacter ℂ l, ‖∑ s ∈ P, χ s‖ ^ 2 ≤
      (l.totient : ℝ) * P.card := by
  classical
  have hcol (s : ℕ) (hs : s ∈ P) :
      (∑ t ∈ P, ∑ χ : DirichletCharacter ℂ l, conj (χ t) * χ s) =
        if IsUnit (s : ZMod l) then (l.totient : ℂ) else 0 := by
    rw [sum_eq_single_of_mem s hs]
    · simp only [orthogonal, true_and]
    · intro t ht hne
      rw [orthogonal, ite_eq_right]
      exact fun h => hne (hP ht hs h.1)
  have he :
      ∑ χ : DirichletCharacter ℂ l, ‖∑ s ∈ P, χ s‖ ^ 2 =
        ∑ s ∈ P, if IsUnit (s : ZMod l) then (l.totient : ℝ) else 0 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', map_sum,
      sum_mul, mul_sum, apply_ite Complex.ofReal, Complex.ofReal_natCast, Complex.ofReal_zero]
    rw [sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_comm]
    exact hcol s hs
  rw [he, mul_comm]
  calc
    _ ≤ ∑ _s ∈ P, (l.totient : ℝ) := sum_le_sum fun _ _ => by
      split <;> simp
    _ = _ := by simp

private lemma expansion (P : Finset ℕ) {Q D : ℕ}
    (hq : ¬ l ∣ Q) (hd : D < l) :
    ((triples P l Q D).card : ℂ) * l.totient =
      ∑ χ : DirichletCharacter ℂ l,
        conj (χ Q) * conj (∑ a ∈ Icc 1 D, χ a) * (∑ s ∈ P, χ s) ^ 2 := by
  classical
  unfold triples
  rw [card_filter, Nat.cast_sum, sum_mul]
  have step (v : ℕ × ℕ × ℕ) (hv : v ∈ Icc 1 D ×ˢ (P ×ˢ P)) :
      ((↑(if (Q : ZMod l) * v.1 = (v.2.1 : ZMod l) * v.2.2 then 1 else 0 : ℕ) : ℂ) *
        l.totient) =
      ∑ χ : DirichletCharacter ℂ l,
        conj (χ ((Q : ZMod l) * v.1)) * χ ((v.2.1 : ZMod l) * v.2.2) := by
    have ha := mem_Icc.mp (mem_product.mp hv).1
    have hu : IsUnit ((Q : ZMod l) * v.1) := by
      rw [isUnit_iff_ne_zero]
      exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff Q l).mp hq)
        (mt (ZMod.natCast_eq_zero_iff v.1 l).mp
          (Nat.not_dvd_of_pos_of_lt ha.1 (ha.2.trans_lt hd)))
    rw [orthogonal]
    simp only [hu, and_true]
    split <;> simp
  rw [sum_congr rfl step, sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  simp only [sum_product, map_mul, pow_two, ← mul_sum, ← sum_mul, ← map_sum]

/-- A count with the principal term explicit, using only the indicated short sum. -/
theorem triple_bound (P : Finset ℕ) {Q D B : ℕ}
    (hP : Set.InjOn (fun x : ℕ => (x : ZMod l)) ↑P)
    (hq : ¬ l ∣ Q) (hd : D < l) (hb : ShortSum l D B) :
    (triples P l Q D).card * l.totient ≤ D * P.card ^ 2 + B * (l.totient * P.card) := by
  classical
  let F (χ : DirichletCharacter ℂ l) := ∑ s ∈ P, χ s
  let G (χ : DirichletCharacter ℂ l) := ∑ a ∈ Icc 1 D, χ a
  have basic (S : Finset ℕ) (χ : DirichletCharacter ℂ l) :
      ‖∑ a ∈ S, χ a‖ ≤ (S.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h := sum_le_sum (s := S) fun i _ => χ.norm_le_one (i : ZMod l)
    simpa only [sum_const, nsmul_eq_mul, mul_one] using h
  have hbound (χ : DirichletCharacter ℂ l) :
      ‖conj (χ Q) * conj (G χ) * (F χ) ^ 2‖ ≤
        (if χ = 1 then (D : ℝ) * P.card ^ 2 else 0) + B * ‖F χ‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_conj, norm_pow]
    have hq' := χ.norm_le_one (Q : ZMod l)
    have hw := mul_le_of_le_one_left (norm_nonneg (G χ)) hq'
    split
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have hl : ‖G χ‖ ≤ (D : ℝ) := by
        simpa [G] using basic (Icc 1 D) χ
      have hr : ‖F χ‖ ≤ (P.card : ℝ) := basic _ _
      exact mul_le_mul (hw.trans hl) (pow_le_pow_left₀ (norm_nonneg _) hr 2)
        (sq_nonneg _) (by positivity)
    · rename_i hne
      rw [zero_add]
      exact mul_le_mul_of_nonneg_right (hw.trans (hb χ hne)) (sq_nonneg _)
  have h := norm_sum_le univ (fun χ : DirichletCharacter ℂ l =>
    conj (χ Q) * conj (G χ) * (F χ) ^ 2)
  have hi := h.trans (sum_le_sum (fun χ _ => hbound χ))
  rw [show (∑ χ : DirichletCharacter ℂ l, conj (χ Q) * conj (G χ) * (F χ) ^ 2) =
    ((triples P l Q D).card : ℂ) * l.totient from (expansion P hq hd).symm,
    norm_mul, Complex.norm_natCast, Complex.norm_natCast, sum_add_distrib,
    sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum] at hi
  have hf : ∑ χ : DirichletCharacter ℂ l, ‖F χ‖ ^ 2 ≤
      (l.totient : ℝ) * P.card := parseval P hP
  have he := hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hf
    (Nat.cast_nonneg B)) _)
  exact_mod_cast he

end Fourier

/-- The integer product, before reduction. -/
def val (v : ℕ × ℕ) := v.1 * v.2

/-- The product set modulo `Q`. -/
def residues (P : Finset ℕ) (Q : ℕ) :=
  (P ×ˢ P).image (fun v => val v % Q)

/-- Equal residues of two ordered products. -/
def collisions (P : Finset ℕ) (Q : ℕ) :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun z => val z.1 % Q = val z.2 % Q

def positive (P : Finset ℕ) (Q : ℕ) :=
  (collisions P Q).filter fun z => val z.2 < val z.1

/-- Pigeonholing the ordered products by their residues. -/
theorem energy_lower (P : Finset ℕ) (Q : ℕ) :
    P.card ^ 4 ≤ (residues P Q).card * (collisions P Q).card := by
  let S := P ×ˢ P
  let g := fun v : ℕ × ℕ => val v % Q
  let V := residues P Q
  let T := fun b => S.filter (fun v => g v = b)
  have hs : S.card = ∑ b ∈ V, (T b).card :=
    card_eq_sum_card_fiberwise (f := g) fun _ h => mem_image_of_mem _ h
  have he : (collisions P Q).card = ∑ b ∈ V, (T b).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (s := collisions P Q) (t := V)
      (f := fun z => g z.1) (fun _ h =>
        mem_image_of_mem _ (mem_product.mp (mem_filter.mp h).1).1)]
    refine sum_congr rfl fun b _ => ?_
    rw [pow_two, ← card_product]
    congr 1
    ext z
    simp only [collisions, T, S, g, mem_filter, mem_product]
    grind
  have hm : P.card ^ 4 = S.card ^ 2 := by
    simp only [S, card_product]
    ring
  rw [hm, hs, he]
  exact sq_sum_le_card_mul_sum_sq

private theorem permutations {s t a b : ℕ} (hs : s.Prime)
    (ha : a.Prime) (hb : b.Prime) (h : s * t = a * b) :
    (a,b) = (s,t) ∨ (a,b) = (t,s) := by
  have hdiv : s ∣ a * b := h ▸ dvd_mul_right s t
  rcases hs.dvd_mul.mp hdiv with hsa | hsb
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs ha).mp hsa
    exact Or.inl (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hs.pos h.symm))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hb).mp hsb
    rw [mul_comm a] at h
    exact Or.inr (Prod.ext (Nat.eq_of_mul_eq_mul_left hs.pos h.symm) rfl)

/-- A zero difference has only the two permutations. Either sign of a nonzero
difference is charged to the positive side. -/
theorem energy_upper {P : Finset ℕ} (Q : ℕ) (hp : ∀ s ∈ P, Nat.Prime s) :
    (collisions P Q).card ≤ 2 * P.card ^ 2 + 2 * (positive P Q).card := by
  let S := P ×ˢ P
  let R := positive P Q
  let A := S.image (fun x => (x, x))
  let B := S.image (fun x => (x, x.swap))
  have hsub : collisions P Q ⊆ (A ∪ B) ∪ (R ∪ R.image Prod.swap) := by
    rintro ⟨⟨s,t⟩,⟨a,b⟩⟩ hz
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    obtain ⟨hst,hab⟩ := mem_product.mp hm
    have hs := hp s (mem_product.mp hst).1
    have ha := hp a (mem_product.mp hab).1
    have hb := hp b (mem_product.mp hab).2
    rcases lt_trichotomy (s*t) (a*b) with h|h|h
    · apply mem_union_right
      apply mem_union_right
      apply mem_image.mpr
      exact ⟨((a,b),(s,t)), mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hab,hst⟩,he.symm⟩,h⟩,rfl⟩
    · apply mem_union_left
      rcases permutations hs ha hb h with h'|h'
      · exact mem_union_left _ (mem_image.mpr ⟨(s,t), hst, Prod.ext rfl h'.symm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(s,t), hst, Prod.ext rfl h'.symm⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
  have hAB : (A ∪ B).card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hR : (R ∪ R.image Prod.swap).card ≤ R.card + R.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add hAB hR))
  simpa only [S, R, card_product, pow_two, two_mul] using h

private lemma gap_eq {P : Finset ℕ} {Q : ℕ} {z : (ℕ × ℕ) × ℕ × ℕ}
    (h : z ∈ positive P Q) :
    val z.1 = val z.2 + Q * ((val z.1 - val z.2) / Q) := by
  obtain ⟨hc, hlt⟩ := mem_filter.mp h
  have he : val z.2 ≡ val z.1 [MOD Q] := (mem_filter.mp hc).2.symm
  rw [Nat.mul_div_cancel' he.dvd', Nat.add_sub_of_le hlt.le]

/-- For a fixed prime `l`, remember the larger product and the quotient
of the difference. The fourth prime is then forced by an integer equality. -/
theorem gap_injection {P : Finset ℕ} {l Q U : ℕ} (hl : 0 < l)
    (hu : ∀ s ∈ P, s ≤ 2 * U) :
    ((positive P Q).filter fun z => z.2.1 = l).card ≤
      (triples P l Q (4 * U ^ 2 / Q)).card := by
  let encode := fun z : (ℕ × ℕ) × ℕ × ℕ => ((val z.1 - val z.2) / Q, z.1)
  refine card_le_card_of_injOn encode ?_ ?_
  · rintro ⟨⟨s,t⟩,⟨k,w⟩⟩ hz
    obtain ⟨hz',hkl⟩ := mem_filter.mp hz
    change k = l at hkl
    subst k
    have hst := (mem_product.mp (mem_filter.mp (mem_filter.mp hz').1).1).1
    have hle : s * t ≤ 4 * U ^ 2 := calc
      s * t ≤ (2 * U) * (2 * U) :=
        Nat.mul_le_mul (hu s (mem_product.mp hst).1) (hu t (mem_product.mp hst).2)
      _ = _ := by ring
    let a := (s * t - l * w) / Q
    have he : s*t = l*w + Q*a := gap_eq hz'
    have hlt : l*w < s*t := (mem_filter.mp hz').2
    have ha : 1 ≤ a := by
      by_contra! h
      rw [show a = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h), mul_zero, add_zero] at he
      exact hlt.ne he.symm
    have ha' : a ≤ 4 * U ^ 2 / Q :=
      Nat.div_le_div_right ((Nat.sub_le _ _).trans hle)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha,ha'⟩,hst⟩,?_⟩
    change (Q : ZMod l) * a = (s : ZMod l) * t
    rw [← Nat.cast_mul, ← Nat.cast_mul, he]
    simp
  · rintro ⟨v,⟨k,w⟩⟩ hx ⟨v',⟨k',w'⟩⟩ hy he
    obtain ⟨hx',hkl⟩ := mem_filter.mp hx
    obtain ⟨hy',hkl'⟩ := mem_filter.mp hy
    change k = l at hkl
    change k' = l at hkl'
    subst k k'
    have hv : v = v' := congrArg Prod.snd he
    subst v'
    have hxv := gap_eq hx'
    have hyv := gap_eq hy'
    have he' : (val v - l * w) / Q = (val v - l * w') / Q := congrArg Prod.fst he
    change val v = l*w + Q*((val v - l*w) / Q) at hxv
    change val v = l*w' + Q*((val v - l*w') / Q) at hyv
    rw [he'] at hxv
    have hww := Nat.eq_of_mul_eq_mul_left hl (Nat.add_right_cancel (hxv.symm.trans hyv))
    rw [hww]

private lemma window_inj {P : Finset ℕ} {l U : ℕ}
    (hu : ∀ s ∈ P, U < s ∧ s ≤ 2 * U) (hl : U < l) :
    Set.InjOn (fun x : ℕ => (x : ZMod l)) ↑P := by
  intro s hs t ht he
  have h1 := hu s hs
  have h2 := hu t ht
  have hd := (ZMod.natCast_eq_natCast_iff s t l).mp he
  have hd1 := Nat.eq_zero_of_dvd_of_lt hd.dvd' (by omega : t - s < l)
  have hd2 := Nat.eq_zero_of_dvd_of_lt hd.symm.dvd' (by omega : s - t < l)
  omega

/-- Aggregate the local counts before solving the quadratic inequality. -/
theorem positive_bound {P : Finset ℕ} {Q U B : ℕ}
    (hp : ∀ s ∈ P, Nat.Prime s) (hu : ∀ s ∈ P, U < s ∧ s ≤ 2 * U)
    (hq : ∀ s ∈ P, ¬s ∣ Q) (hw : 4 * U ≤ Q)
    (hb : ∀ s ∈ P, ShortSum s (4 * U ^ 2 / Q) B) :
    (positive P Q).card * Q ≤ 4 * U * P.card ^ 3 + B * Q * P.card ^ 2 := by
  let D := 4 * U ^ 2 / Q
  let S := positive P Q
  let N := fun l => (S.filter fun z => z.2.1 = l).card
  have htot : S.card = ∑ l ∈ P, N l :=
    card_eq_sum_card_fiberwise (s := S) (t := P) (f := fun z => z.2.1) fun _ hz =>
      (mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2).1
  have each (l : ℕ) (hl : l ∈ P) :
      N l * Q ≤ 4 * U * P.card ^ 2 + B * Q * P.card := by
    have hprime := hp l hl
    let : Fact l.Prime := ⟨hprime⟩
    have hl' := (hu l hl).1
    have hd : D ≤ U := Nat.div_le_of_le_mul (by
      calc
        4 * U ^ 2 = 4 * U * U := by ring
        _ ≤ Q * U := Nat.mul_le_mul_right U hw)
    have hc : N l * l.totient ≤ D * P.card ^ 2 + B * (l.totient * P.card) :=
      (Nat.mul_le_mul_right l.totient (gap_injection hprime.pos (fun s h => (hu s h).2))).trans
        (triple_bound P (window_inj hu hl') (hq l hl) (hd.trans_lt hl') (hb l hl))
    have hφ : U ≤ l.totient := by rw [Nat.totient_prime hprime]; omega
    have hD : D * Q ≤ 4 * U * l.totient :=
      (Nat.div_mul_le_self _ _).trans (by rw [pow_two, ← mul_assoc]; gcongr)
    apply Nat.le_of_mul_le_mul_right _ (Nat.totient_pos.mpr hprime.pos)
    calc
      N l * Q * l.totient = N l * l.totient * Q := by ring
      _ ≤ (D * P.card ^ 2 + B * (l.totient * P.card)) * Q := Nat.mul_le_mul_right Q hc
      _ = D * Q * P.card ^ 2 + B * Q * P.card * l.totient := by ring
      _ ≤ 4 * U * l.totient * P.card ^ 2 + B * Q * P.card * l.totient := by gcongr
      _ = _ := by ring
  change S.card * Q ≤ _
  rw [htot, sum_mul]
  refine (sum_le_sum each).trans ?_
  rw [sum_const, smul_eq_mul]
  exact le_of_eq (by ring)

/-- The energy estimate only needs a bound on the number of product residues.
There is no cyclicity or order hypothesis. -/
theorem product_bound {P : Finset ℕ} {Q U B f C : ℕ}
    (hp : ∀ s ∈ P, Nat.Prime s) (hu : ∀ s ∈ P, U < s ∧ s ≤ 2 * U)
    (hq : ∀ s ∈ P, ¬s ∣ Q) (hQ : 0 < Q) (hw : 4 * U ≤ Q)
    (hb : ∀ s ∈ P, ShortSum s (4 * U ^ 2 / Q) B)
    (hf : (residues P Q).card ≤ f) (hfU : f * U ≤ C * Q) :
    P.card ^ 2 ≤ 8 * C * P.card + 2 * f * (B + 1) := by
  by_cases hm : P.card = 0
  · simp [hm]
  have hl := energy_lower P Q
  have hr := energy_upper Q hp
  have ha := positive_bound hp hu hq hw hb
  have h := hl.trans (Nat.mul_le_mul hf hr)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P.card ^ 2 * Q by positivity)
  calc
    P.card ^ 2 * (P.card ^ 2 * Q) = P.card ^ 4 * Q := by ring
    _ ≤ f * (2 * P.card ^ 2 + 2 * (positive P Q).card) * Q := Nat.mul_le_mul_right Q h
    _ = 2 * f * (P.card ^ 2 * Q + (positive P Q).card * Q) := by ring
    _ ≤ 2 * f * (P.card ^ 2 * Q + (4 * U * P.card ^ 3 + B * Q * P.card ^ 2)) := by gcongr
    _ = 8 * (f * U) * P.card ^ 3 + 2 * f * (B+1) * (P.card ^ 2 * Q) := by ring
    _ ≤ 8 * (C * Q) * P.card ^ 3 + 2 * f * (B+1) * (P.card ^ 2 * Q) := by gcongr
    _ = _ := by ring

/-- For `Q = q²`, a short sum bound of order `K U / q` gives a square-root
bound for the prime count, with the dependence on the cofactor retained. -/
theorem square_root {P : Finset ℕ} {q U B f C K : ℕ}
    (hp : ∀ s ∈ P, Nat.Prime s) (hu : ∀ s ∈ P, U < s ∧ s ≤ 2 * U)
    (hq : ∀ s ∈ P, ¬s ∣ q ^ 2) (hpos : 0 < q) (hw : 4 * U ≤ q ^ 2)
    (hb : ∀ s ∈ P, ShortSum s (4 * U ^ 2 / q ^ 2) B)
    (hf : (residues P (q ^ 2)).card ≤ f) (hfU : f * U ≤ C * q ^ 2)
    (hk : B * q ≤ K * U) :
    P.card ≤ 16 * C ∨ P.card ^ 2 ≤ 4 * (f + K * C * q) := by
  have he := product_bound hp hu hq (pow_pos hpos 2) hw hb hf hfU
  have hfb : f * B ≤ K * C * q := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      f * B * q = f * (B * q) := by ring
      _ ≤ f * (K * U) := Nat.mul_le_mul_left _ hk
      _ = K * (f * U) := by ring
      _ ≤ K * (C * q ^ 2) := Nat.mul_le_mul_left _ hfU
      _ = _ := by ring
  by_cases h : P.card ≤ 16 * C
  · exact Or.inl h
  right
  have hhalf := Nat.mul_le_mul_right P.card (le_of_not_ge h)
  nlinarith only [he, hfb, hhalf]

end
end Yamamura.Research.UpperProductEnergy

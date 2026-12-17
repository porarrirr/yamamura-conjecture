module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short fractions in a multiplicatively closed set of residues

The numerator and denominator are retained separately when multiplying.
Reducing the product too early would lose control of the multiplicity.
-/

public section
namespace Yamamura.Research.LocalCosetMoment

open Finset

/-- For a subgroup of units, the cardinality is the sum of squares of the
numbers of integers from [1,X] in its unit cosets. -/
def pairs (N : ℕ) (S : Finset ℕ) (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 X) ×ˢ (Icc 1 X)).filter fun z =>
    N.Coprime z.1 ∧ N.Coprime z.2 ∧ ∃ a ∈ S, z.1 ≡ a * z.2 [MOD N]

def reduced (N : ℕ) (S : Finset ℕ) (X : ℕ) : Finset (ℕ × ℕ) :=
  (pairs N S X).filter fun z => z.1.Coprime z.2

variable {N X D : ℕ} {S : Finset ℕ}

private theorem mem {x y : ℕ} :
    (x,y) ∈ pairs N S X ↔
      (1 ≤ x ∧ x ≤ X) ∧ (1 ≤ y ∧ y ≤ X) ∧ N.Coprime x ∧ N.Coprime y ∧
        ∃ a ∈ S, x ≡ a * y [MOD N] := by
  simp only [pairs, mem_filter, mem_product, mem_Icc, and_assoc]

/-- The square of the number of pairs is controlled by the longer interval
and two ordinary divisor bounds. -/
theorem square_pairs
    (hm : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, a*b ≡ c [MOD N])
    (hd : ∀ z : ℕ, z ≤ X^2 → z.divisors.card ≤ D) :
    (pairs N S X).card ^ 2 ≤ D^2 * (pairs N S (X^2)).card := by
  let P := pairs N S X
  let code : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun z =>
    (z.1.1 * z.2.1, z.1.2 * z.2.2)
  have hcode : ∀ z ∈ P ×ˢ P, code z ∈ pairs N S (X^2) := by
    rintro ⟨⟨x,y⟩,u,v⟩ hz
    obtain ⟨hx,hy,hx',hy',a,ha,he⟩ := mem.mp (mem_product.mp hz).1
    obtain ⟨hu,hv,hu',hv',b,hb,hf⟩ := mem.mp (mem_product.mp hz).2
    obtain ⟨c,hc,hg⟩ := hm a ha b hb
    apply mem.mpr
    rw [sq]
    refine ⟨⟨Nat.mul_pos hx.1 hu.1, Nat.mul_le_mul hx.2 hu.2⟩,
      ⟨Nat.mul_pos hy.1 hv.1, Nat.mul_le_mul hy.2 hv.2⟩,
      hx'.mul_right hu', hy'.mul_right hv', c, hc, ?_⟩
    exact (he.mul hf).trans (by rw [mul_mul_mul_comm a y b v]; exact hg.mul_right _)
  rw [sq (pairs N S X).card, ← card_product]
  apply card_le_mul_card_image_of_maps_to hcode
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy,_⟩ := mem.mp hxy
  have hf : ∀ z ∈ (P ×ˢ P).filter (fun z => code z = (x,y)),
      z.1.1 * z.2.1 = x ∧ z.1.2 * z.2.2 = y := by
    intro z hz
    exact Prod.mk.inj (mem_filter.mp hz).2
  refine le_trans (card_le_card_of_injOn Prod.fst
    (t := x.divisors ×ˢ y.divisors) ?_ ?_) ?_
  · intro z hz
    obtain ⟨ha,hb⟩ := hf z hz
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_,ha.symm⟩, by omega⟩,
      Nat.mem_divisors.mpr ⟨⟨_,hb.symm⟩, by omega⟩⟩
  · rintro ⟨⟨a,b⟩,u,v⟩ hz ⟨⟨c,d⟩,w,t⟩ ht he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨ha,hb,_⟩ := mem.mp (mem_product.mp (mem_filter.mp hz).1).1
    have hu := Nat.mul_left_cancel ha.1 ((hf _ hz).1.trans (hf _ ht).1.symm)
    have hv := Nat.mul_left_cancel hb.1 ((hf _ hz).2.trans (hf _ ht).2.symm)
    exact Prod.ext rfl (Prod.ext hu hv)
  · rw [card_product, sq]
    exact Nat.mul_le_mul (hd x hx.2) (hd y hy.2)

/-- Split non-reduced labels by their actual common factor. -/
theorem split_pairs :
    (pairs N S X).card ≤ ∑ g ∈ Icc 1 X, (reduced N S (X/g)).card := by
  rw [← card_sigma]
  let encode : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun z =>
    ⟨z.1.gcd z.2, z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2⟩
  let decode : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun z => (z.1 * z.2.1, z.1 * z.2.2)
  have hinv : Function.LeftInverse decode encode := by
    rintro ⟨a,b⟩
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))
  apply card_le_card_of_injOn encode _ hinv.injective.injOn
  rintro ⟨x,y⟩ hz
  obtain ⟨hx,hy,hx',hy',a,ha,he⟩ := mem.mp hz
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx.1
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dy : g ∣ y := Nat.gcd_dvd_right _ _
  have h1 := Nat.le_of_dvd hx.1 dx
  have h2 := Nat.le_of_dvd hy.1 dy
  refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hg,h1.trans hx.2⟩, mem_filter.mpr
    ⟨mem.mpr ⟨⟨Nat.div_pos h1 hg,Nat.div_le_div_right hx.2⟩,
      ⟨Nat.div_pos h2 hg,Nat.div_le_div_right hy.2⟩,
      hx'.of_dvd_right (Nat.div_dvd_of_dvd dx), hy'.of_dvd_right (Nat.div_dvd_of_dvd dy),
      a,ha,?_⟩,Nat.coprime_div_gcd_div_gcd hg⟩⟩
  apply Nat.ModEq.cancel_left_of_coprime (hx'.of_dvd_right dx)
  change g * (x/g) ≡ g * (a * (y/g)) [MOD N]
  rw [Nat.mul_div_cancel' dx, mul_left_comm, Nat.mul_div_cancel' dy]
  exact he

private def slot (N X x y : ℕ) := x * X^2 / (y * N)

private theorem slot_le {x y : ℕ} (hn : 0 < N) (hy : 0 < y) (hxy : x ≤ y) :
    slot N X x y ≤ X^2 / N := by
  apply (Nat.le_div_iff_mul_le hn).mpr
  apply Nat.le_of_mul_le_mul_left _ hy
  calc
    _ = y * N * slot N X x y := by ring
    _ ≤ x * X^2 := Nat.mul_div_le _ _
    _ ≤ y * X^2 := Nat.mul_le_mul_right _ hxy

private theorem slot_cmp {x y u v : ℕ} (hn : 0 < N)
    (hy : 0 < y) (hv : 0 < v) (hy' : y ≤ X) (hv' : v ≤ X)
    (hc : x*v ≡ u*y [MOD N]) (he : slot N X x y = slot N X u v) :
    x*v ≤ u*y := by
  have hp : 0 < X := hy.trans_le hy'
  have hil : slot N X u v * (v * N) ≤ u * X^2 :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hv hn)).mp le_rfl
  have hih : x * X^2 < (slot N X u v + 1) * (y * N) := by
    rw [← he]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hy hn)).mp (Nat.lt_succ_self _)
  apply hc.le_of_lt_add
  apply Nat.lt_of_mul_lt_mul_left (a := X^2)
  have hb : y*v ≤ X^2 := (Nat.mul_le_mul hy' hv').trans_eq (sq _).symm
  nlinarith only [Nat.mul_lt_mul_of_pos_right hih hv, Nat.mul_le_mul_right y hil,
    Nat.mul_le_mul_right N hb]

private theorem ratio_eq {x y u v : ℕ} (hn : 0 < N)
    (hx : 0 < x) (hu : 0 < u) (hy : 0 < y) (hv : 0 < v)
    (hy' : y ≤ X) (hv' : v ≤ X) (hx' : x.Coprime y) (hu' : u.Coprime v)
    (hc : x*v ≡ u*y [MOD N]) (he : slot N X x y = slot N X u v) :
    x = u ∧ y = v := by
  have eq := (slot_cmp hn hy hv hy' hv' hc he).antisymm
    (slot_cmp hn hv hy hv' hy' hc.symm he.symm)
  have hxu : x = u := Nat.dvd_antisymm
    (hx'.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right x v : x ∣ u*y))
    (hu'.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right u y : u ∣ x*v))
  subst u
  exact ⟨rfl, (Nat.mul_left_cancel hx eq).symm⟩

/-- A modular determinant gap in each of the two orientations. -/
theorem reduced_bound (hn : 0 < N) :
    (reduced N S X).card ≤ S.card * (2 * (X^2 / N + 1)) := by
  let A (a : ℕ) := (reduced N S X).filter fun z => z.1 ≡ a * z.2 [MOD N]
  have hcov : reduced N S X ⊆ S.biUnion A := by
    rintro ⟨x,y⟩ hz
    obtain ⟨_,_,_,_,a,ha,he⟩ := mem.mp (mem_filter.mp hz).1
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hz,he⟩⟩
  refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  let pack : ℕ × ℕ → Bool × ℕ := fun z =>
    if z.1 ≤ z.2 then (true, slot N X z.1 z.2) else (false, slot N X z.2 z.1)
  have bound : (univ ×ˢ range (X^2 / N + 1) : Finset (Bool × ℕ)).card =
      2 * (X^2 / N + 1) := by simp
  rw [← bound]
  apply card_le_card_of_injOn pack
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,_⟩ := mem.mp (mem_filter.mp (mem_filter.mp hz).1).1
    apply mem_product.mpr
    refine ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    by_cases h : x ≤ y
    · simpa [pack, h] using slot_le (X := X) hn hy.1 h
    · simpa [pack, h] using slot_le (X := X) hn hx.1 (le_of_not_ge h)
  · rintro ⟨x,y⟩ hz ⟨u,v⟩ hw he
    obtain ⟨hz',ha⟩ := mem_filter.mp hz
    obtain ⟨hw',hb⟩ := mem_filter.mp hw
    obtain ⟨hz'',hxy⟩ := mem_filter.mp hz'
    obtain ⟨hw'',huv⟩ := mem_filter.mp hw'
    obtain ⟨hx,hy,_⟩ := mem.mp hz''
    obtain ⟨hu,hv,_⟩ := mem.mp hw''
    have hc : x*v ≡ u*y [MOD N] :=
      (ha.mul_right v).trans (by rw [mul_right_comm a y v]; exact (hb.mul_right y).symm)
    by_cases h : x ≤ y <;> by_cases k : u ≤ v <;>
      simp [pack, h, k] at he
    · exact Prod.ext_iff.mpr (ratio_eq hn hx.1 hu.1 hy.1 hv.1 hy.2 hv.2 hxy huv hc he)
    · have he' : y*u ≡ v*x [MOD N] := by rw [mul_comm y, mul_comm v]; exact hc.symm
      exact Prod.ext_iff.mpr (ratio_eq hn hy.1 hv.1 hx.1 hu.1 hx.2 hu.2
        (Nat.Coprime.symm hxy) (Nat.Coprime.symm huv) he' he).symm

variable {r : ℕ} {M A : ℝ}

/-- Convert a bound for primitive fractions through r to all pairs at any
length. The harmonic sum is kept explicit. -/
theorem spread (hr : 0 < r) (hM : 0 ≤ M)
    (hm : ∀ y : ℕ, 1 ≤ y → y ≤ r → ((reduced (r^2) S y).card : ℝ) ≤ M * y)
    (hA : ∑ g ∈ Icc 1 X, (1 : ℝ)/g ≤ A) :
    ((pairs (r^2) S X).card : ℝ) ≤
      A * X * (M + 4 * S.card * X / (r : ℝ)^2) := by
  have hr' : (0:ℝ) < r := by positivity
  have hb : ∀ y : ℕ, 1 ≤ y → y ≤ X →
      ((reduced (r^2) S y).card : ℝ) ≤ y * (M + 4 * S.card * X / (r : ℝ)^2) := by
    intro y hy hyx
    by_cases hw : y ≤ r
    · rw [mul_comm]
      exact (hm y hy hw).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
    have h1 : (1:ℝ) ≤ (y : ℝ)^2 / (r : ℝ)^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [one_mul]
      exact_mod_cast Nat.pow_le_pow_left (le_of_not_ge hw) 2
    have h2 : (((y^2/r^2 : ℕ)) : ℝ) ≤ (y : ℝ)^2 / (r : ℝ)^2 := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < (r:ℝ)^2)).mpr
      exact_mod_cast Nat.div_mul_le_self (y^2) (r^2)
    calc
      _ ≤ (S.card : ℝ) * (2 * (((y^2/r^2 : ℕ) : ℝ) + 1)) := by
        exact_mod_cast reduced_bound (S := S) (X := y) (pow_pos hr 2)
      _ ≤ S.card * (2 * ( (y : ℝ)^2 / (r : ℝ)^2 + (y : ℝ)^2 / (r : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add h2 h1) (by norm_num)) (by positivity)
      _ = y * (4 * S.card * y / (r : ℝ)^2) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_add_of_nonneg_of_le hM
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hyx) (by positivity)) (by positivity)
  calc
    _ ≤ ∑ g ∈ Icc 1 X, ((reduced (r^2) S (X/g)).card : ℝ) := by
      exact_mod_cast split_pairs (N := r^2) (S := S) (X := X)
    _ ≤ ∑ g ∈ Icc 1 X, (1:ℝ)/g * X * (M + 4 * S.card * X / (r:ℝ)^2) := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hg
      refine (hb _ (Nat.div_pos h2 h1) (Nat.div_le_self _ _)).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [div_mul_eq_mul_div, one_mul]
      exact Nat.cast_div_le
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity)

private theorem fourth_bound {x f b R : ℝ} (hx : 0 < x) (hf : 0 ≤ f)
    (hb : 0 ≤ b) (hR : 0 < R) (hshort : M*x ≤ 4*f)
    (hpow : (M*x)^2 ≤ b*x^2*(M + 4*f*x^2/R)) (hM : 0 ≤ M) :
    M ≤ 2*b ∨ R*M^4 ≤ 128*b*f^3 := by
  have h : M^2 ≤ b*(M + 4*f*x^2/R) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
    nlinarith only [hpow]
  by_cases hs : M ≤ 2*b
  · exact Or.inl hs
  right
  have hu : M^2 ≤ 8*b*f*x^2/R := by
    rw [mul_add, ← mul_div_assoc, div_eq_mul_inv] at h
    rw [div_eq_mul_inv]
    have hi := mul_le_mul_of_nonneg_right (le_of_not_ge hs) hM
    nlinarith only [h, hi]
  have hv := (le_div_iff₀ hR).mp hu
  calc
    R*M^4 = M^2*R*M^2 := by ring
    _ ≤ 8*b*f*x^2*M^2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ = 8*b*f*(M*x)^2 := by ring
    _ ≤ 8*b*f*(4*f)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hshort 2) (by positivity)
    _ = _ := by ring

/-- One short-direction density controls the second moments at every
length. Either it is small or it satisfies a quartic inequality. -/
theorem density (hr : 0 < r)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, a*b ≡ c [MOD r^2])
    (hd : ∀ z : ℕ, z ≤ r^2 → z.divisors.card ≤ D)
    (hA : ∑ g ∈ Icc 1 (r^2), (1:ℝ)/g ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧
      (M ≤ 2 * ((D:ℝ)^2 * A) ∨
        (r:ℝ)^2 * M^4 ≤ 128 * ((D:ℝ)^2 * A) * (S.card:ℝ)^3) ∧
      ∀ X : ℕ, ∀ B : ℝ, (∑ g ∈ Icc 1 X, (1:ℝ)/g) ≤ B →
        ((pairs (r^2) S X).card : ℝ) ≤
          B * X * (M + 4 * S.card * X / (r:ℝ)^2) := by
  have hA0 : 0 ≤ A := le_trans (sum_nonneg fun _ _ => by positivity) hA
  let ρ (y : ℕ) := ((reduced (r^2) S y).card : ℝ) / y
  obtain ⟨x,hx,hmax⟩ := exists_max_image (Icc 1 r) ρ
    ⟨1, mem_Icc.mpr ⟨le_rfl,hr⟩⟩
  obtain ⟨hx1,hxr⟩ := mem_Icc.mp hx
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x from hx1)
  let M := ρ x
  have hM : 0 ≤ M := by unfold M ρ; positivity
  have he : M*x = ((reduced (r^2) S x).card : ℝ) := div_mul_cancel₀ _ hx0.ne'
  have hm : ∀ y : ℕ, 1 ≤ y → y ≤ r → ((reduced (r^2) S y).card : ℝ) ≤ M * y := by
    intro y hy hy'
    have hy0 : (0:ℝ) < y := by exact_mod_cast (show 0 < y from hy)
    exact (div_le_iff₀ hy0).mp (hmax y (mem_Icc.mpr ⟨hy,hy'⟩))
  refine ⟨M,hM,?_,fun _ _ h => spread hr hM hm h⟩
  have hxx : x^2 ≤ r^2 := Nat.pow_le_pow_left hxr 2
  have hsmall : M*x ≤ 4 * (S.card : ℝ) := by
    rw [he]
    have hu : x^2/r^2 ≤ 1 := (Nat.div_le_iff_le_mul (pow_pos hr 2)).mpr (by
      have : 0 < r^2 := by positivity
      omega)
    have hv := (reduced_bound (X := x) (S := S) (pow_pos hr 2)).trans
      (Nat.mul_le_mul_left S.card (show 2 * (x^2/r^2+1) ≤ 4 by omega))
    rw [mul_comm]
    exact_mod_cast hv
  apply fourth_bound hx0 (Nat.cast_nonneg _) (by positivity) (by positivity) hsmall _ hM
  have hs : ∑ g ∈ Icc 1 (x^2), (1:ℝ)/g ≤ A :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hxx)
      (fun _ _ _ => by positivity)).trans hA
  have hsq := square_pairs (X := x) hS (fun z hz => hd z (hz.trans hxx))
  have hc : (reduced (r^2) S x).card ≤ (pairs (r^2) S x).card := card_filter_le _ _
  have hf := (Nat.pow_le_pow_left hc 2).trans hsq
  rw [he]
  calc
    _ ≤ (D:ℝ)^2 * (pairs (r^2) S (x^2)).card := by exact_mod_cast hf
    _ ≤ (D:ℝ)^2 * (A * ((x^2 : ℕ) : ℝ) *
        (M + 4 * S.card * ((x^2 : ℕ) : ℝ) / (r:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (spread hr hM hm hs) (by positivity)
    _ = _ := by push_cast; ring

end Yamamura.Research.LocalCosetMoment

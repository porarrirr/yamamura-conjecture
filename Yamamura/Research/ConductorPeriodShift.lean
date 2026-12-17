module

public import Yamamura.Research.AtomTransfer
public import Yamamura.Research.OddSquareReduction
import Yamamura.Research.ActualBinaryResultant
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

/-! # Repeating independent sets of conductors at one fixed degree

The sign tests are on the small indices in D. The conclusion is on the actual
integer resultants at the translated indices d * q^t, with no change to n.
A single shift works for every subset, even when the periods share factors.
One can also choose separate multiples of a common period for each column.
-/

@[expose] public section
namespace Yamamura.Research.ConductorPeriodShift

open Polynomial Finset AtomTransfer

theorem two_unit {p : ℕ} (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp

theorem nonsquare_of_minus {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {x : ZMod p} (h : x ^ (p / 2) = -1) : ¬ IsSquare x := by
  have hx : x ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega)] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  have htwo := two_unit (p := p) (by omega)
  intro hs
  have he := (ZMod.euler_criterion p hx).mp hs
  exact htwo (by linear_combination h - he)

/-- Increasing the exponent of an existing prime amounts to substitution. -/
theorem expand_eval_pow {q d : ℕ} (hq : q.Prime) (hd : q ∣ d)
    {R : Type*} [CommRing R] (x : R) (t : ℕ) :
    eval x (cyclotomic (d * q^t) R) = eval (x ^ (q^t)) (cyclotomic d R) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hq
      (dvd_mul_of_dvd_left hd (q^t)), expand_eval, ih, ← pow_mul, mul_comm q]

theorem eval_period {p q d t : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hq : q.Prime) (hd : q ∣ d) (ht : q^t ≡ 1 [MOD p - 1]) :
    eval (-2 : ZMod p) (cyclotomic (d * q^t) (ZMod p)) =
      eval (-2 : ZMod p) (cyclotomic d (ZMod p)) := by
  have hb := two_unit (p := p) (by omega)
  have hf := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr hb)
  rw [expand_eval_pow hq hd, pow_eq_pow_mod _ hf,
    show q^t % (p-1) = 1 % (p-1) from ht, ← pow_eq_pow_mod 1 hf, pow_one]

/-- Each row has exactly one negative Euler value. The period relation may
use a proper divisor of Euler's totient of p-1. -/
structure Row (n : ℕ) (D : Finset ℕ) (i p : ℕ) : Prop where
  prime : p.Prime
  large : 5 ≤ p
  band : ∃ e : ℕ, 0 < e ∧ 2 * p^e ≤ n ∧ n < 3 * p^e
  signs : ∀ d ∈ D,
    (eval (-2 : ZMod p) (cyclotomic d (ZMod p))) ^ (p / 2) =
      if d = i then -1 else 1

def shift (q t : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.image (fun d => d * q^t)

/-- One diagonal entry rules out every square relation containing that index. -/
theorem Row.reject {n q p i : ℕ} {D T : Finset ℕ} (row : Row n D i p)
    (hq : q.Prime) (hd : ∀ d ∈ D, 2 < d ∧ q ∣ d)
    (t : ℕ → ℕ) (ht : ∀ d ∈ D, q^(t d) ≡ 1 [MOD p-1])
    (hinj : Set.InjOn (fun d => d * q^(t d)) ↑D) (hT : T ⊆ D) (hi : i ∈ T) :
    ¬ IsSquare ((∏ d ∈ T.image (fun d => d * q^(t d)), actual n d : ℤ) : ℚ) := by
  let : Fact p.Prime := ⟨row.prime⟩
  have hp := row.large
  have hgt : ∀ d ∈ T.image (fun d => d * q^(t d)), 2 < d := by
    intro d h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (hd j (hT hj)).1.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq.pos))
  obtain ⟨e,he,hl,hu⟩ := row.band
  rw [Rat.isSquare_intCast_iff]
  apply transfer (p := p) (by omega) he hl hu _ hgt
  let y (d : ℕ) := eval (-2 : ZMod p) (cyclotomic d (ZMod p))
  have hneg : (∏ d ∈ T.image (fun d => d * q^(t d)), y d) ^ (p / 2) = -1 := by
    rw [prod_image (hinj.mono (show (↑T : Set ℕ) ⊆ ↑D from hT)), ← prod_pow,
      prod_eq_single_of_mem i hi]
    · unfold y
      rw [eval_period (by omega) hq (hd i (hT hi)).2 (ht i (hT hi)), row.signs i (hT hi), ite_eq_left rfl]
    · intro j hj hji
      unfold y
      rw [eval_period (by omega) hq (hd j (hT hj)).2 (ht j (hT hj)), row.signs j (hT hj), ite_eq_right hji]
  exact nonsquare_of_minus hp hneg

/-- All nonempty subset products are nonsquare over the rationals. -/
def Independent (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ¬ IsSquare ((∏ d ∈ T, actual n d : ℤ) : ℚ)

/-- Each column may be translated independently. The sign equations themselves
rule out a collision of two translated conductors. -/
theorem mixed {n q : ℕ} {D : Finset ℕ} (hq : q.Prime)
    (hd : ∀ d ∈ D, 2 < d ∧ q ∣ d) (p : ℕ → ℕ)
    (rows : ∀ i ∈ D, Row n D i (p i)) (t : ℕ → ℕ)
    (ht : ∀ i ∈ D, ∀ d ∈ D, q^(t d) ≡ 1 [MOD p i - 1]) :
    Set.InjOn (fun d => d * q^(t d)) ↑D ∧
    Independent n (D.image (fun d => d * q^(t d))) := by
  classical
  have hinj : Set.InjOn (fun d => d * q^(t d)) ↑D := by
    intro i hi j hj heq
    by_contra hne
    let : Fact (p i).Prime := ⟨(rows i hi).prime⟩
    have hp := (rows i hi).large
    have evals (d : ℕ) (h : d ∈ D) :
        (eval (-2 : ZMod (p i)) (cyclotomic (d * q^(t d)) (ZMod (p i)))) ^ (p i / 2) =
          if d = i then -1 else 1 := by
      rw [eval_period (by omega) hq (hd d h).2 (ht i hi d h), (rows i hi).signs d h]
    have ha := evals i hi
    change i * q^(t i) = j * q^(t j) at heq
    rw [heq, evals j hj, ite_eq_right (Ne.symm hne), ite_eq_left rfl] at ha
    have htwo := two_unit (p := p i) (by omega)
    exact htwo (by linear_combination ha)
  refine ⟨hinj, ?_⟩
  intro T hT hne
  let U := D.filter fun d => d * q^(t d) ∈ T
  have eq : U.image (fun d => d * q^(t d)) = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨d,hd',rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hd').2
    · intro hx
      obtain ⟨d,hd',rfl⟩ := mem_image.mp (hT hx)
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd',hx⟩,rfl⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hT hx)
  rw [← eq]
  exact (rows i hi).reject hq hd t (ht i hi) hinj (filter_subset _ D) (mem_filter.mpr ⟨hi,hx⟩)

theorem synchronized {n q t : ℕ} {D : Finset ℕ} (hq : q.Prime)
    (hd : ∀ d ∈ D, 2 < d ∧ q ∣ d) (p : ℕ → ℕ)
    (rows : ∀ i ∈ D, Row n D i (p i))
    (ht : ∀ i ∈ D, q^t ≡ 1 [MOD p i - 1]) :
    Independent n (shift q t D) := by
  exact (mixed hq hd p rows (fun _ => t) (fun i hi _ _ => ht i hi)).2

/-- The common period can be taken to be the lcm. -/
theorem repeat_at_multiples {n q L t : ℕ} {D : Finset ℕ} (hq : q.Prime)
    (hd : ∀ d ∈ D, 2 < d ∧ q ∣ d) (p : ℕ → ℕ)
    (rows : ∀ i ∈ D, Row n D i (p i))
    (period : ∀ i ∈ D, q^L ≡ 1 [MOD p i - 1]) (ht : L ∣ t) :
    Independent n (shift q t D) := by
  apply synchronized hq hd p rows
  intro i hi
  obtain ⟨b,rfl⟩ := ht
  rw [pow_mul]
  simpa only [one_pow] using (period i hi).pow b

/-- Any interval of P^|D| consecutive shifts contains a simultaneous return.
Neither D nor the interval start depends on the subset to be tested. -/
theorem every_window {n q P : ℕ} {D : Finset ℕ} (hq : q.Prime)
    (hd : ∀ d ∈ D, 2 < d ∧ q ∣ d) (p : ℕ → ℕ)
    (rows : ∀ i ∈ D, Row n D i (p i))
    (hc : ∀ i ∈ D, q.Coprime (p i - 1)) (hb : ∀ i ∈ D, p i ≤ P)
    (a : ℕ) : ∃ t, a ≤ t ∧ t < a + P ^ D.card ∧
      Independent n (shift q t D) := by
  let T (i : ℕ) := (p i - 1).totient
  let L := ∏ i ∈ D, T i
  have hpos : 0 < L := prod_pos fun i hi =>
    Nat.totient_pos.mpr (by have := (rows i hi).large; omega)
  have hle : L ≤ P ^ D.card := by
    rw [← prod_const]
    exact prod_le_prod fun i hi => (Nat.totient_le _).trans
      ((Nat.sub_le _ _).trans (hb i hi))
  have step (i : ℕ) (hi : i ∈ D) : q^L ≡ 1 [MOD p i - 1] := by
    obtain ⟨k,hk⟩ := dvd_prod_of_mem T hi
    change L = T i * k at hk
    rw [hk, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient (hc i hi)).pow k
  by_cases h : a % L = 0
  · exact ⟨a, le_rfl, by omega, repeat_at_multiples hq hd p rows step
      (Nat.dvd_of_mod_eq_zero h)⟩
  have hmod := Nat.mod_lt a hpos
  have hdiv := Nat.div_add_mod a L
  refine ⟨L * (a / L + 1), ?_, ?_, repeat_at_multiples hq hd p rows step
    (dvd_mul_right _ _)⟩ <;> rw [Nat.mul_add, mul_one] <;> omega

open TruncatedLogConductorProduct

/-- At odd square degree a square discriminant forces *every* nonempty
deletion from the independent set to leave a nonsquare product. -/
theorem Independent.after_deletion {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    {S T : Finset ℕ} (ind : Independent (m^2) S)
    (hs : S ⊆ (m^2).divisors.erase 1) (ht : T ⊆ S) (hne : T.Nonempty)
    (hdisc : IsSquare (truncatedLog (m^2)).discr) :
    ¬ IsSquare ((∏ d ∈ (m^2).divisors.erase 1 \ T, actual (m^2) d : ℤ) : ℚ) := by
  let U := (m^2).divisors.erase 1
  let C : ℚ := ((∏ d ∈ U \ T, actual (m^2) d : ℤ) : ℚ)
  let A : ℚ := ((∏ d ∈ T, actual (m^2) d : ℤ) : ℚ)
  have hC : C ≠ 0 := by
    unfold C
    rw [Int.cast_ne_zero, prod_ne_zero_iff]
    intro d hd
    obtain ⟨hd1,hdv⟩ := mem_erase.mp (mem_sdiff.mp hd).1
    have hd0 := Nat.pos_of_mem_divisors hdv
    exact ClearedTruncatedLog.nonzero_actual_resultant _ _ (by nlinarith) (by omega)
  have hCA : C * A = (conductorProduct (m^2) : ℚ) := by
    unfold C A
    rw [← Int.cast_mul, prod_sdiff (ht.trans hs)]
    rfl
  have hsquare : IsSquare (C * A) := hCA.symm ▸
    conductorProduct_isSquare_of_discr_isSquare (pow_two m) ho hdisc
  obtain ⟨z,hz⟩ := hsquare
  rintro ⟨x,hx⟩
  change C = x * x at hx
  have hx0 : x ≠ 0 := by
    intro he
    exact hC (by rw [hx, he, zero_mul])
  apply ind T ht hne
  refine ⟨z / x, ?_⟩
  change A = z / x * (z / x)
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hx0 hx0), ← hx, mul_comm A C]
  exact hz

/-- Conversely one square complement gives the required symmetric group. -/
theorem Independent.symmetric_of_deletion {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    {S T : Finset ℕ} (ind : Independent (m^2) S)
    (hs : S ⊆ (m^2).divisors.erase 1) (ht : T ⊆ S) (hne : T.Nonempty)
    (hc : IsSquare ((∏ d ∈ (m^2).divisors.erase 1 \ T, actual (m^2) d : ℤ) : ℚ)) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) :=
  (OddSquare.galois_iff hm).mpr fun h => ind.after_deletion hm ho hs ht hne h hc

/-- A window of admissible divisors, including its endpoint, suffices.
Return the same set for all deletions and keep its exact cardinality. -/
theorem window_obstruction {m q P : ℕ} {D : Finset ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (hq : q.Prime) (hd : ∀ d ∈ D, 2 < d ∧ q ∣ d) (p : ℕ → ℕ)
    (rows : ∀ i ∈ D, Row (m^2) D i (p i))
    (hc : ∀ i ∈ D, q.Coprime (p i - 1)) (hb : ∀ i ∈ D, p i ≤ P)
    (a : ℕ) (hdiv : ∀ d ∈ D, d * q^(a + P^D.card - 1) ∣ m^2) :
    ∃ t, a ≤ t ∧ t < a + P^D.card ∧
      (shift q t D).card = D.card ∧ shift q t D ⊆ (m^2).divisors.erase 1 ∧
      Independent (m^2) (shift q t D) ∧
      (IsSquare (truncatedLog (m^2)).discr →
        ∀ T ⊆ shift q t D, T.Nonempty →
          ¬ IsSquare ((∏ d ∈ (m^2).divisors.erase 1 \ T, actual (m^2) d : ℤ) : ℚ)) := by
  obtain ⟨t,ht,ht',hi⟩ := every_window hq hd p rows hc hb a
  have hpos := Nat.pow_pos (n := t) hq.pos
  have hs : shift q t D ⊆ (m^2).divisors.erase 1 := by
    intro x hx
    obtain ⟨d,hd',rfl⟩ := mem_image.mp hx
    have hg := (hd d hd').1.trans_le (Nat.le_mul_of_pos_right d hpos)
    exact mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.mul_dvd_mul_left d (pow_dvd_pow q (by omega))) (hdiv d hd'),
        pow_ne_zero _ (by omega)⟩⟩
  refine ⟨t,ht,ht',?_,hs,hi,fun h T hT hne => hi.after_deletion hm ho hs hT hne h⟩
  exact card_image_of_injective _ fun _ _ he => Nat.mul_right_cancel hpos he

end Yamamura.Research.ConductorPeriodShift

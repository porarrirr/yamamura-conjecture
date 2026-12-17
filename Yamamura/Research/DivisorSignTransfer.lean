module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.OddSquareCriterion
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Simultaneous square-class tests for the conductors of a fixed degree -/

@[expose] public section
namespace Yamamura.Research.DivisorSignTransfer

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct Finset
open scoped symmDiff

def ds (s : ℕ) : Finset ℕ := s.divisors.erase 1

noncomputable def packet (n d : ℕ) : ℤ :=
  (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

/-- Different products may use different primes. Zero entries outside the
selected columns do not impair a witness. -/
def Test (n : ℕ) (T : Finset ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ 5 ≤ p ∧ 0 < e ∧ 2*p^e ≤ n ∧ n < 3*p^e ∧
      ¬ IsSquare (∏ s ∈ T, (3 * (2^s+1) : ZMod p))

def Separates (n : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ ds n → T.Nonempty → Test n T

/-- The only omitted test is precisely the one which is unavailable on
the residual set. Tests involving n and another column are retained. -/
def SeparatesProper (n : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ ds n → T.Nonempty → T ≠ {n} → Test n T

private theorem overlap (a b : Finset ℕ) (f : ℕ → ℤ) :
    (∏ i ∈ a, f i) * (∏ i ∈ b, f i) =
      (∏ i ∈ a ∆ b, f i) * (∏ i ∈ a ∩ b, f i)^2 := by
  have hu : (a ∆ b) ∪ (a ∩ b) = a ∪ b := symmDiff_sup_inf a b
  have hd : Disjoint (a ∆ b) (a ∩ b) := disjoint_symmDiff_inf a b
  rw [← prod_union_inter, ← hu, prod_union hd, pow_two, mul_assoc]

/-- Descending elimination over the divisor poset. Keeping the extra
integer square on the right avoids any division by packet values. -/
theorem expansion (n : ℕ) (f : ℕ → ℤ) (k : ℕ) (S : Finset ℕ)
    (hs : S ⊆ ds n) (hk : ∀ s ∈ S, s ≤ k) :
    ∃ T ⊆ ds n, (∀ t ∈ T, t ≤ k) ∧ (S.Nonempty → T.Nonempty) ∧
      (∀ u, T = {u} → S = ds u) ∧
      ∃ z : ℤ, (∏ s ∈ T, ∏ d ∈ ds s, f d) = (∏ d ∈ S, f d) * z^2 := by
  induction k generalizing S with
  | zero =>
    have h0 : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s h
      exact (Nat.not_lt_of_ge (hk s h)) (Nat.pos_of_mem_divisors (mem_erase.mp (hs h)).2)
    subst S
    exact ⟨∅, empty_subset _, hk, id, by simp, 1, by simp⟩
  | succ k ih =>
    by_cases h : k+1 ∈ S
    · let L := (ds (k+1)).erase (k+1)
      let A := S.erase (k+1)
      have hm := mem_erase.mp (hs h)
      have hself : k+1 ∈ ds (k+1) :=
        mem_erase.mpr ⟨hm.1, Nat.mem_divisors_self _ (by omega)⟩
      have hsmall (t : ℕ) (ht : t ∈ L ∆ A) : t ∈ ds n ∧ t ≤ k := by
        rcases mem_union.mp (symmDiff_subset_union ht) with ht | ht
        · obtain ⟨hne, ht⟩ := mem_erase.mp ht
          obtain ⟨h1, ht⟩ := mem_erase.mp ht
          have hd := Nat.dvd_of_mem_divisors ht
          have := Nat.le_of_dvd (Nat.succ_pos k) hd
          obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hm.2
          exact ⟨mem_erase.mpr ⟨h1, Nat.mem_divisors.mpr ⟨hd.trans hdn, hn⟩⟩, by omega⟩
        · obtain ⟨hne, ht⟩ := mem_erase.mp ht
          have := hk t ht
          exact ⟨hs ht, by omega⟩
      obtain ⟨T, hT, hb, hnon, _, z, hz⟩ := ih (L ∆ A) (fun _ ht => (hsmall _ ht).1)
        (fun _ ht => (hsmall _ ht).2)
      have hmt : k+1 ∉ T := fun ht => Nat.not_succ_le_self k (hb _ ht)
      refine ⟨insert (k+1) T, insert_subset (hs h) hT, ?_, fun _ => insert_nonempty _ _, ?_,
        (∏ i ∈ L ∩ (L ∆ A), f i) * z, ?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact le_rfl
        · exact (hb _ ht).trans k.le_succ
      · intro u hu
        have hku : k+1 = u := mem_singleton.mp (hu ▸ mem_insert_self _ _)
        subst u
        have heq : L = A := by
          by_contra hne
          obtain ⟨t, ht⟩ := hnon (nonempty_iff_ne_empty.mpr (symmDiff_eq_empty.not.mpr hne))
          have ht' : t ∈ insert (k+1) T := mem_insert_of_mem ht
          rw [hu, mem_singleton] at ht'
          exact hmt (ht' ▸ ht)
        change (ds (k+1)).erase (k+1) = S.erase (k+1) at heq
        rw [← insert_erase h, ← heq, insert_erase hself]
      · have hmprod : (∏ d ∈ ds (k+1), f d) = f (k+1) * ∏ d ∈ L, f d :=
          (mul_prod_erase _ f hself).symm
        have hsprod : (∏ d ∈ S, f d) = f (k+1) * ∏ d ∈ A, f d :=
          (mul_prod_erase _ f h).symm
        have hi := overlap L (L ∆ A) f
        rw [symmDiff_symmDiff_cancel_left] at hi
        rw [prod_insert hmt, hz, hmprod, hsprod, mul_assoc, ← mul_assoc (∏ d ∈ L, f d), hi]
        ring
    · obtain ⟨T, hT, hb, hn, hu, hz⟩ := ih S hs (by
        intro s ht
        have hne : s ≠ k+1 := fun he => h (he ▸ ht)
        have := hk s ht
        omega)
      exact ⟨T, hT, fun t ht => (hb t ht).trans k.le_succ, hn, hu, hz⟩

private theorem product_eq (n k : ℕ) :
    (∏ d ∈ ds (2*k+1), packet n d) =
      (bandGeom ℤ k).resultant (bandIntegral n (bandLCM n)) (2*k) n := by
  have hdeg : (integralPoly n (denominator n)).natDegree = n := by
    have hn : (denominator n : ℚ) ≠ 0 := by exact_mod_cast denominator_ne_zero n
    rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)),
      map_leastCommonMultiple, natDegree_C_mul hn, TruncatedLogBasic.natDegree_truncatedLog]
  have hs : ∏ d ∈ (2*k+1).divisors.erase 1, (cyclotomic d ℤ).leadingCoeff ≠ 0 := by
    simp [(cyclotomic.monic _ ℤ).leadingCoeff]
  unfold packet ds
  rw [← resultant_prod_left _ _ _ _ hs le_rfl, prod_cyclotomic_eq_geom_sum (by omega) ℤ,
    hdeg]
  change (bandGeom ℤ k).resultant _ (bandGeom ℤ k).natDegree n = _
  rw [bandGeom_natDegree]
  rfl

/-- The band belongs to n. The length s is arbitrary and need not be
prime to p. Only the coefficient and 3 are inverted. -/
theorem residue {p n e s : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (he : 0 < e) (hl : 2*p^e ≤ n) (hu : n < 3*p^e) (hs : Odd s) :
    ∃ w : ZMod p, 3 * (2^s+1) = ((∏ d ∈ ds s, packet n d : ℤ) : ZMod p) * w^2 := by
  obtain ⟨k, rfl⟩ := hs
  let L := bandLCM n
  have hmax : ¬ p^(e+1) ∣ L := by
    apply prime_pow_not_dvd_bandLCM hp.out (by omega)
    rw [pow_succ, mul_comm (p^e) p]
    exact hu.trans_le (Nat.mul_le_mul_right (p^e) (show 3 ≤ p by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let c : ZMod p := ((L/(2*p^e) : ℕ) : ZMod p)
  have hc : c ≠ 0 := by
    intro hc0
    have hd := (prime_dvd_quotient_iff_not_pow_dvd hp.out
      (dvd_bandLCM n (p^e) (Nat.pow_pos hp.out.pos) (by omega))
      hmax (dvd_bandLCM _ _ (by omega) hl)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hc0)
    exact hd ⟨2, mul_comm _ _⟩
  have hv : ((∏ d ∈ ds (2*k+1), packet n d : ℤ) : ZMod p) =
      c ^ (2*k) * ((2^(2*k+1)+1)/3) := by
    rw [product_eq]
    exact secondBandIntegral_resultant_mod_length he hl hu (dvd_bandLCM _) hmax h3
  refine ⟨3 / c^k, ?_⟩
  rw [hv, pow_mul' c 2 k]
  field_simp

private theorem transfer {n : ℕ} (hn : Odd n)
    {S : Finset ℕ} (hs : S ⊆ ds n) (hne : S.Nonempty)
    (h : ∀ T : Finset ℕ, T ⊆ ds n → T.Nonempty → (T = {n} → S = ds n) → Test n T) :
    ¬ IsSquare ((∏ d ∈ S, packet n d : ℤ) : ℚ) := by
  have hb (s : ℕ) (ht : s ∈ S) : s ≤ n :=
    Nat.le_of_dvd hn.pos (Nat.dvd_of_mem_divisors (mem_erase.mp (hs ht)).2)
  obtain ⟨T, ht, _, hT, hu, z, hz⟩ := expansion n (packet n) n S hs hb
  obtain ⟨p, e, hp, h5, he, hl, hu, hneg⟩ := h T ht (hT hne) (hu n)
  let : Fact p.Prime := ⟨hp⟩
  have hlocal (s : ℕ) (hs : s ∈ T) :
      ∃ w : ZMod p, 3 * (2^s+1) = ((∏ d ∈ ds s, packet n d : ℤ) : ZMod p) * w^2 :=
    residue h5 he hl hu (hn.of_dvd_nat (Nat.dvd_of_mem_divisors (mem_erase.mp (ht hs)).2))
  let w := fun s => if hmem : s ∈ T then Classical.choose (hlocal s hmem) else 0
  have hh : (∏ s ∈ T, (3 * (2^s+1) : ZMod p)) =
      ∏ s ∈ T, ((∏ d ∈ ds s, packet n d : ℤ) : ZMod p) * (w s)^2 := by
    refine prod_congr rfl fun s hs => ?_
    unfold w
    rw [dite_eq_left hs]
    exact Classical.choose_spec (hlocal s hs)
  conv_rhs at hh => rw [prod_mul_distrib, prod_pow, ← Int.cast_prod, hz]
  intro hsq
  obtain ⟨a, ha⟩ := Rat.isSquare_intCast_iff.mp hsq
  apply hneg
  refine ⟨(a : ZMod p) * (z : ZMod p) * (∏ i ∈ T, w i), ?_⟩
  rw [hh, ha, Int.cast_mul, Int.cast_mul, Int.cast_pow]
  ring

/-- No nonempty proper subproduct is a square, even when no prime
detects the full product. -/
theorem proper {n : ℕ} (hn : Odd n) (h : SeparatesProper n)
    {S : Finset ℕ} (hs : S ⊆ ds n) (hne : S.Nonempty) (hp : S ≠ ds n) :
    ¬ IsSquare ((∏ d ∈ S, packet n d : ℤ) : ℚ) :=
  transfer hn hs hne fun T ht ht' hu => h T ht ht' (fun he => hp (hu he))

/-- Any nonempty product of the actual conductor resultants is nonsquare
over the rationals under the elementary separation hypothesis. -/
theorem independent {n : ℕ} (hn : Odd n) (h : Separates n)
    {S : Finset ℕ} (hs : S ⊆ ds n) (hne : S.Nonempty) :
    ¬ IsSquare ((∏ d ∈ S, packet n d : ℤ) : ℚ) :=
  transfer hn hs hne fun T ht ht' _ => h T ht ht'

theorem symmetric {m : ℕ} (hm : 3 ≤ m) (ho : m % 2 = 1) (h : Separates (m^2)) :
    ¬ IsSquare (truncatedLog (m^2)).discr ∧
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  have hm2 : 1 < m^2 := one_lt_pow₀ (by omega) (by decide)
  have hne : (ds (m^2)).Nonempty :=
    ⟨m^2, mem_erase.mpr ⟨by omega, Nat.mem_divisors_self _ (by omega)⟩⟩
  have hd : ¬ IsSquare (truncatedLog (m^2)).discr := fun hsq =>
    independent (Nat.odd_iff.mpr ho).pow h (Subset.refl _) hne
      (conductorProduct_isSquare_of_discr_isSquare (pow_two m) (Nat.odd_iff.mpr ho) hsq)
  exact ⟨hd, (OddSquare.galois_iff hm).mpr hd⟩

end Yamamura.Research.DivisorSignTransfer

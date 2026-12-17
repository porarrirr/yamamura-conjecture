module

public import Yamamura.Research.OddSquareCriterion
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A second-band test with one exceptional residue

If the entire period divides n − 1, the usual test gives 9. Retain a
factor b of a period and require only the complementary factor d to
divide n − 1. The table at p tests every nonzero residue at once.
-/

@[expose] public section
namespace Yamamura.Research.OneResidue

open Finset OddSquare

/-- The coefficients of the table are independent of the input degree. -/
def Row (p b d : ℕ) : Prop :=
  1 < b ∧ d % b = 1 ∧ ((2 : ZMod p)^d)^b = 1 ∧
    ∀ r : ℕ, 0 < r → r < b →
      ¬ IsSquare (3 * (2 * ((2 : ZMod p)^d)^r + 1))

/-- At an admissible exponent this holds for arbitrary sign tables. -/
theorem value {p b d n : ℕ} (hd : d % b = 1) (hper : ((2 : ZMod p)^d)^b = 1)
    (hn : 0 < n) (hm : d ∣ n - 1) :
    (2 : ZMod p)^n = 2 * ((2 : ZMod p)^d)^((n-1) % b) := by
  obtain ⟨k, hk⟩ := hm
  have hr : (n-1) % b = k % b := by
    rw [hk, Nat.mul_mod, hd, one_mul, Nat.mod_mod]
  rw [hr, ← pow_eq_pow_mod k hper, ← pow_mul, ← hk, ← pow_succ', Nat.sub_add_cancel hn]

/-- An exact test, including the positive sign at the exceptional residue. -/
theorem detects_iff {p b d m : ℕ} (h : Row p b d) (hp : p.Prime) (h5 : 5 ≤ p)
    (hband : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hm : 0 < m) (hd : d ∣ m^2 - 1) :
    Detects m p ↔ ¬ b ∣ m^2 - 1 := by
  obtain ⟨hb, he, hper, htab⟩ := h
  have hv := value he hper (pow_pos hm 2) hd
  constructor
  · intro ht hdiv
    apply ht.2.2.2
    rw [hv, Nat.mod_eq_zero_of_dvd hdiv, pow_zero]
    exact ⟨3, by ring⟩
  intro hmiss
  refine ⟨hp, h5, hband, ?_⟩
  rw [hv]
  exact htab _ (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hmiss))
    (Nat.mod_lt _ (by omega))

/-- A failed cofactor is accounted for by at least one missing prime. -/
private theorem missing {v n : ℕ} (hs : Squarefree v) (hn : 0 < n)
    (h : ¬ v ∣ n) : ∃ q ∈ v.primeFactors, ¬ q ∣ n := by
  by_contra! hall
  apply h
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact (Nat.prod_primeFactors_dvd_iff hn.ne').mpr fun q hq =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hall q hq, hn.ne'⟩

/-- Many tests survive simultaneously. The small part g p of d p is
already covered by n − 1. Only prime divisors of the variable part v p
are charged, once per incidence. All surviving primes work on the
specified root and on their own infinite towers. -/
theorem many {m b : ℕ} (hm : 3 ≤ m) (ho : m % 2 = 1) (hb : ¬ b ∣ m^2 - 1)
    (P Q : Finset ℕ) (g v : ℕ → ℕ)
    (hrow : ∀ p ∈ P, Row p b (g p * v p))
    (hband : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hg : ∀ p ∈ P, g p ∣ m^2 - 1 ∧ (g p).Coprime (v p))
    (hv : ∀ p ∈ P, Squarefree (v p) ∧ (v p).primeFactors ⊆ Q) :
    ∃ S : Finset ℕ, S ⊆ P ∧
      P.card ≤ S.card + ∑ q ∈ Q.filter (fun q => ¬ q ∣ m^2 - 1),
        (P.filter (fun p => q ∣ v p)).card ∧
      ∀ p ∈ S, Detects m p ∧ ∀ a : ℕ,
        ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
        Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  let E := Q.filter (fun q => ¬ q ∣ m^2 - 1)
  let F := fun q => P.filter (fun p => q ∣ v p)
  let S := P.filter (fun p => v p ∣ m^2 - 1)
  refine ⟨S, filter_subset _ _, ?_, ?_⟩
  · have hcover : P ⊆ S ∪ E.biUnion F := by
      intro p hp
      by_cases hd : v p ∣ m^2 - 1
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, hd⟩)
      have hn : 0 < m^2 - 1 := by
        have := Nat.pow_le_pow_left hm 2
        omega
      obtain ⟨q, hq, hbad⟩ := missing (hv p hp).1 hn hd
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨q, mem_filter.mpr ⟨(hv p hp).2 hq, hbad⟩,
          mem_filter.mpr ⟨hp, Nat.dvd_of_mem_primeFactors hq⟩⟩)
    exact (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  intro p h
  obtain ⟨hp, hd⟩ := mem_filter.mp h
  obtain ⟨hp', h5, hw⟩ := hband p hp
  obtain ⟨hdiv, hc⟩ := hg p hp
  have ht := (detects_iff (hrow p hp) hp' h5 hw (by omega)
    (hc.mul_dvd_of_dvd_of_dvd hdiv hd)).mpr hb
  exact ⟨ht, ht.tower ho⟩

private theorem nine_prime : Nat.Prime 1322173 := by
  have hg : Nat.gcd 1322173 (Nat.factorial 1150) = 1 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun j hj hle hd => ?_⟩
  have hjl : j ≤ 1150 := le_trans hle (by decide +kernel)
  have hh := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < j) hjl)
  rw [hg, Nat.dvd_one] at hh
  omega

private theorem cast_powMod (x y p : ℕ) :
    (Nat.powMod x y p : ZMod p) = (x : ZMod p)^y := by
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]

/-- One nontrivial prime-power table. Its eight entries also test
nonunits modulo 9. The complement is 4 · 19 · 1933. -/
theorem nine_row : Row 1322173 9 146908 := by
  let p : ℕ := 1322173
  have hp : p.Prime := nine_prime
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨by decide, by decide, ?_, ?_⟩
  · change ((2 : ZMod p)^146908)^9 = 1
    have h : Nat.powMod 2 (146908*9) p = 1 := by decide +kernel
    simpa only [cast_powMod, Nat.cast_ofNat, Nat.cast_one, pow_mul] using
      congrArg (fun a : ℕ => (a : ZMod p)) h
  intro r hpos hlt
  have table : ∀ i : Fin 9, i.val ≠ 0 →
      Nat.powMod (3 * (2 * Nat.powMod 2 (146908*i.val) p + 1)) 661086 p = p-1 := by
    decide +kernel
  have he := congrArg (fun a : ℕ => (a : ZMod p)) (table ⟨r, hlt⟩ hpos.ne')
  simp only [cast_powMod, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hp.one_lt.le,
    Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self, zero_sub, pow_mul] at he
  rintro ⟨x, hx⟩
  change 3 * (2 * ((2 : ZMod p)^146908)^r + 1) = x*x at hx
  rw [hx, ← pow_two, ← pow_mul] at he
  by_cases hx0 : x = 0
  · rw [hx0, zero_pow (by decide)] at he
    exact one_ne_zero (neg_eq_zero.mp he.symm)
  change x^(p-1) = -1 at he
  rw [ZMod.pow_card_sub_one_eq_one hx0] at he
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by decide)
  exact h2 (by linear_combination he)

/-- In every band of this prime the single excluded residue is exact. -/
theorem nine {m e : ℕ} (he : 0 < e) (hl : 2*1322173^e ≤ m^2)
    (hu : m^2 < 3*1322173^e) (hm : 0 < m) (hd : 146908 ∣ m^2 - 1) :
    Detects m 1322173 ↔ ¬ 9 ∣ m^2 - 1 :=
  detects_iff nine_row nine_prime (by decide) ⟨e, he, hl, hu⟩ hm hd

end Yamamura.Research.OneResidue

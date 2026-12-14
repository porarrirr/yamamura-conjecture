module

public import Yamamura.Research.ComplexConjugation
public import Yamamura.Research.PrimeIrreducibility
public import Yamamura.Research.OddSquareGalois
import all Yamamura.Research.LongPrimeLocalDegree
import all Yamamura.Research.DiscriminantGaloisBridge
import Mathlib.FieldTheory.IsRealClosed.Real

/-! # Irreducibility and alternating containment, with the exceptional small ranges -/

public noncomputable section
namespace Yamamura.Research.DegreeGalois

open Polynomial DiscriminantGaloisBridge

/-- For an even degree a single odd long prime suffices: any proper rational
factorisation would have two odd degrees, and hence would give a real root.
In particular this handles degrees 4, 6, and 10. -/
theorem even_irreducible {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (ho : Odd p)
    (h1 : p < 2*m) (h2 : 2*m < 2*p) : Irreducible (truncatedLog (2*m)) := by
  have hn : 0 < (truncatedLog (2*m)).natDegree := by
    rw [TruncatedLogBasic.natDegree_truncatedLog]
    omega
  refine ⟨not_isUnit_of_natDegree_pos _ hn, ?_⟩
  intro a b hab
  have hf0 := ne_zero_of_natDegree_gt hn
  have hab0 : a*b ≠ 0 := hab ▸ hf0
  by_contra! hnu
  have ha : 0 < a.natDegree := Nat.pos_of_ne_zero fun h =>
    hnu.1 (LongPrimeLocalDegree.isUnit_of_natDegree_zero (left_ne_zero_of_mul hab0) h)
  have hb : 0 < b.natDegree := Nat.pos_of_ne_zero fun h =>
    hnu.2 (LongPrimeLocalDegree.isUnit_of_natDegree_zero (right_ne_zero_of_mul hab0) h)
  let : Fact p.Prime := ⟨hp⟩
  have had : Odd a.natDegree := by
    have dich := LongPrimeLocalDegree.factor_degree_dichotomy (2*m) p h1 h2 hab ha hb
    rw [Nat.odd_iff] at ho ⊢
    omega
  let φ := algebraMap ℚ ℝ
  have ha' : Odd (a.map φ).natDegree := by
    rwa [natDegree_map_eq_of_injective φ.injective]
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ha'
  have haz : aeval x a = 0 := by
    rw [← eval_map_algebraMap]
    exact hx
  have hpos := ComplexConjugation.truncatedLog_eval_pos_of_even hm x
  rw [hab, map_mul, haz, zero_mul] at hpos
  exact lt_irrefl _ hpos

/-- All degrees from 4 upward; lower degrees have direct symmetric endpoints. -/
theorem irreducible {n : ℕ} (hn : 4 ≤ n) : Irreducible (truncatedLog n) := by
  by_cases h : 12 ≤ n
  · exact OddSquare.irreducible (.inr h)
  have : n ≤ 11 := by omega
  interval_cases n
  · exact even_irreducible (m := 2) (p := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact PrimeDegree.truncatedLog_irreducible_of_prime (by decide)
  · exact even_irreducible (m := 3) (p := 5) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact PrimeDegree.truncatedLog_irreducible_of_prime (by decide)
  · exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes 8 5 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OddSquare.irreducible (.inl rfl)
  · exact even_irreducible (m := 5) (p := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact PrimeDegree.truncatedLog_irreducible_of_prime (by decide)

theorem alternating {n : ℕ} (hn : 8 ≤ n) :
    alternatingRoots (truncatedLog n) ≤ (rootAction (truncatedLog n)).range := by
  classical
  have hd := TruncatedLogBasic.natDegree_truncatedLog n
  have hir := irreducible (show 4 ≤ n by omega)
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) hir (hd.symm ▸ hn) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  rw [hd] at hb hf
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree
    (truncatedLog n) hir x hdegree

theorem symmetric_iff {n : ℕ} (hn : 8 ≤ n) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) ↔
      ¬ IsSquare (truncatedLog n).discr := by
  have hd := TruncatedLogBasic.natDegree_truncatedLog n
  refine ⟨fun h => OddSquare.nonsquare_of_symmetric (irreducible (by omega)).separable
    (by omega) ?_, fun h => yamamura_of_alternating_and_nonsquare (by omega) h (alternating hn)⟩
  rw [hd]
  exact h

/-- A transposition alone would not suffice in composite degree.  A long
prime cycle first certifies primitivity by the block argument of #132. -/
theorem symmetric_of_swap {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (hpn : p < n) (hnp : n < 2*p)
    [DecidableEq ((truncatedLog n).rootSet (truncatedLog n).SplittingField)]
    (hswap : ∃ g ∈ (rootAction (truncatedLog n)).range, g.IsSwap) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  classical
  let f := truncatedLog n
  let G := rootAction f
  let α := f.rootSet f.SplittingField
  have hir : Irreducible f := irreducible hn
  have hcard : Fintype.card α = n :=
    (card_rootSet_eq_natDegree hir.separable (SplittingField.splits f)).trans
      (TruncatedLogBasic.natDegree_truncatedLog n)
  let : MulAction.IsPretransitive f.Gal α :=
    Gal.galAction_isPretransitive f f.SplittingField hir
  let : MulAction.IsPretransitive G.range α :=
    ⟨fun x y => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq f.Gal x y
      exact ⟨⟨G g, g, rfl⟩, hg⟩⟩
  have hGcard : Nat.card f.Gal = Nat.card G.range :=
    Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective f f.SplittingField)).toEquiv
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p n hpn hnp
  have hdvd : p ∣ Nat.card G.range := hGcard ▸
    JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree f hir x hdegree
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hgord : orderOf (g : Equiv.Perm α) = p :=
    (orderOf_injective G.range.subtype Subtype.val_injective g).trans hg
  have hbig : Fintype.card α < 2*p := hcard.symm ▸ hnp
  have hcyc : (g : Equiv.Perm α).IsCycle :=
    Equiv.Perm.isCycle_of_prime_order' (hgord ▸ hp) (hgord.symm ▸ hbig)
  have hsupp : (g : Equiv.Perm α).support.card = p := hcyc.orderOf.symm.trans hgord
  have hprim := JordanPrimeCycle.jordan_isPreprimitive_of_long_cycle G.range hcyc
    g.property (hsupp ▸ hp) (hsupp.symm ▸ hbig)
  obtain ⟨τ, hτ, hsw⟩ := hswap
  have htop := Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim τ hsw hτ
  have hsur : Function.Surjective G := MonoidHom.range_eq_top.mp htop
  let e := MulEquiv.ofBijective G ⟨Gal.galActionHom_injective f f.SplittingField, hsur⟩
  exact ⟨e.trans (Fintype.equivFinOfCardEq hcard).permCongrHom⟩

end Yamamura.Research.DegreeGalois

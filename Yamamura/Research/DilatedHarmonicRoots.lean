module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # From dilated intersections to a bound for one geometric orbit

The auxiliary-polynomial argument giving a bound for intersections is
a separate input. Neither rationality of roots nor splitting is needed here.
-/

public section
namespace Yamamura.Research.DilatedHarmonicRoots

open Polynomial Finset

/-- Count ordered pairs of different roots by their ratio. A bound on
each dilated intersection suffices, in any characteristic. -/
theorem ratio_bound {K : Type*} [Field K] [DecidableEq K] {s : Finset K} {d L : ℕ}
    (hd : 0 < d) (hs : ∀ x ∈ s, x^d = 1)
    (hc : ∀ a : K, a ≠ 0 → a ≠ 1 → (s.filter (fun x => a*x ∈ s)).card ≤ L) :
    s.card * (s.card - 1) ≤ L * (d - 1) := by
  have hn (x : K) (hx : x ∈ s) : x ≠ 0 := by
    intro h
    have he := hs x hx
    rw [h, zero_pow hd.ne'] at he
    exact zero_ne_one he
  let roots := nthRootsFinset d (1 : K)
  have hr : roots.card ≤ d := by
    unfold roots
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots d 1)
  have one : (1 : K) ∈ roots := (mem_nthRootsFinset hd 1).mpr (one_pow d)
  rw [Nat.mul_sub_one, ← offDiag_card]
  apply le_trans _ (Nat.mul_le_mul_left L (show (roots.erase 1).card ≤ d-1 by
    rw [card_erase_of_mem one]
    omega))
  apply card_le_mul_card_image_of_maps_to (f := fun t : K × K => t.2/t.1)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp h
    apply mem_erase.mpr
    exact ⟨fun he => hne ((div_eq_one_iff_eq (hn x hx)).mp he).symm,
      (mem_nthRootsFinset hd 1).mpr (by
        change (y/x)^d = 1
        rw [div_pow, hs x hx, hs y hy, div_one])⟩
  · intro a ha
    obtain ⟨ha1, ha'⟩ := mem_erase.mp ha
    have ha0 : a ≠ 0 := by
      have h := (mem_nthRootsFinset hd 1).mp ha'
      rintro rfl
      rw [zero_pow hd.ne'] at h
      exact zero_ne_one h
    apply le_trans _ (hc a ha0 ha1)
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ h
      obtain ⟨hxy, he⟩ := mem_filter.mp h
      obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hxy
      have ey : y = a*x := (div_eq_iff (hn x hx)).mp he
      exact mem_filter.mpr ⟨hx, ey ▸ hy⟩
    · rintro ⟨x,y⟩ h ⟨v,w⟩ h' (eq : x = v)
      subst v
      have hx : x ∈ s := (mem_offDiag.mp (mem_filter.mp h).1).1
      have ey : y = a*x := (div_eq_iff (hn x hx)).mp (mem_filter.mp h).2
      have ew : w = a*x := (div_eq_iff (hn x hx)).mp (mem_filter.mp h').2
      rw [ey, ew]

/-- Feasibility of the two-logarithm degree and linear-equation counts.
Here A = D = h³, B = h², the two logarithms have total degree ≤ 2h²,
and T counts their monomials. Both inequalities clear denominators. -/
theorem parameters {h j : ℕ} (hh : 3 ≤ h) (hj : 4*h^8 ≤ j) :
    let A := h^3
    let B := h^2
    let D := h^3
    let T := (2*h^2+1)*(h^2+1)
    2*T*A + T*T ≤ 2*j + T ∧
      6*D*A*B + 3*D^2*(A+2*B) + 4*D^3 < 6*A*B*T := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hh
  dsimp only
  constructor
  · apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hj) _)
    ring_nf
    omega
  · ring_nf
    omega

/-- From the degree estimate after substitution to the eighth power bound.
The choice of h corresponds to the range 4h⁸ ≤ j < 4(h+1)⁸. -/
theorem intersection_exponent {h j L : ℕ} (hh : 3 ≤ h)
    (ha : 4*h^8 ≤ j) (hb : j < 4*(h+1)^8) (hc : h*L ≤ 3*h+3*j) :
    L^8 ≤ 5^8*j^7 := by
  have ht : 24*h ≤ j := by
    apply le_trans _ ha
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hh
    ring_nf
    omega
  have hd : 5^8*j ≤ (8*h)^8 := by
    apply le_trans (Nat.mul_le_mul_left _ hb.le)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hh
    ring_nf
    omega
  have he : 8*h*L ≤ 25*j := by rw [mul_assoc]; omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8*h)^8)
  calc
    _ = (8*h*L)^8 := (mul_pow _ _ _).symm
    _ ≤ (25*j)^8 := Nat.pow_le_pow_left he _
    _ = 5^8*j*(5^8*j^7) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd

/-- A uniform two-dilate estimate bounds the size of any subset of d-th
roots of unity obeying it, including a single Frobenius orbit. -/
theorem orbit_bound {K : Type*} [Field K] [DecidableEq K] {s : Finset K} {d L j : ℕ}
    (hd : 0 < d) (hj : 0 < j) (hs : ∀ x ∈ s, x^d = 1)
    (hc : ∀ a : K, a ≠ 0 → a ≠ 1 → (s.filter (fun x => a*x ∈ s)).card ≤ L)
    (hl : L^8 ≤ 5^8*j^7) :
    s.card^16 ≤ 6^8*d^8*j^7 := by
  have hsize : s.card ≤ d := by
    have hsub : s ⊆ nthRootsFinset d (1 : K) :=
      fun x hx => (mem_nthRootsFinset hd 1).mpr (hs x hx)
    rw [nthRootsFinset_def] at hsub
    exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_nthRoots d 1))
  have hr := (ratio_bound hd hs hc).trans (Nat.mul_le_mul_left L (Nat.sub_le d 1))
  rw [Nat.mul_sub_one] at hr
  have hsq : s.card^2 ≤ (L+1)*d := by
    rw [pow_two, add_mul, one_mul]
    omega
  have hplus : (L+1)^8 ≤ 6^8*j^7 := by
    by_cases ht : L < 5
    · exact (Nat.pow_le_pow_left (show L+1 ≤ 6 by omega) _).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have ht' : 5*(L+1) ≤ 6*L := by omega
    apply le_of_mul_le_mul_left _ (by decide : 0 < (5:ℕ)^8)
    calc
      _ = (5*(L+1))^8 := (mul_pow _ _ _).symm
      _ ≤ (6*L)^8 := Nat.pow_le_pow_left ht' _
      _ = 6^8*L^8 := mul_pow _ _ _
      _ ≤ 6^8*(5^8*j^7) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  calc
    _ = (s.card^2)^8 := by rw [← pow_mul]
    _ ≤ ((L+1)*d)^8 := Nat.pow_le_pow_left hsq _
    _ = (L+1)^8*d^8 := mul_pow _ _ _
    _ ≤ 6^8*j^7*d^8 := Nat.mul_le_mul_right _ hplus
    _ = _ := by ring

end Yamamura.Research.DilatedHarmonicRoots

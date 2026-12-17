module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed Euclidean algorithm for the Jacobi tests at powers of two -/

@[expose] public section
namespace Yamamura.Research.SignedEuclid

/-- The bit is carried by the parity of the opposite matrix entry. -/
def term (u c : ℕ) : ℕ := if c % 2 = 0 then 2^u - 1 else 2^u + 1

private lemma oddTerm {u : ℕ} (hu : 0 < u) (c : ℕ) : Odd (term u c) := by
  have h : 2 ∣ (2 : ℕ)^u := dvd_pow_self _ hu.ne'
  rw [Nat.odd_iff, term]
  have := Nat.two_pow_pos u
  split <;> omega

private lemma plus {u c : ℕ} (hu : 2 ≤ u) (hc : c % 2 ≠ 0) : term u c % 4 = 1 := by
  have h : 2^2 ∣ (2 : ℕ)^u := pow_dvd_pow _ hu
  rw [term, ite_eq_right hc]
  omega

private lemma exchange {u v C D : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hb : (C*u+D*v) % 2 = 1) :
    jacobiSym (term u D) (term v C) = jacobiSym (term v C) (term u D) := by
  by_cases h : D % 2 = 0
  · have hc : C % 2 ≠ 0 := by
      intro he
      simp [Nat.add_mod, Nat.mul_mod, h, he] at hb
    exact jacobiSym.quadratic_reciprocity_one_mod_four' (oddTerm (by omega) _) (plus hv hc)
  exact jacobiSym.quadratic_reciprocity_one_mod_four (plus hu h) (oddTerm (by omega) _)

private lemma castTerm (u c : ℕ) : (term u c : ℤ) =
    if c % 2 = 0 then (2:ℤ)^u - 1 else (2:ℤ)^u + 1 := by
  have h : 1 ≤ (2:ℕ)^u := Nat.one_le_pow u 2 (by decide)
  simp only [term, Nat.cast_ite, Nat.cast_sub h, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]

private lemma subtract {u v : ℕ} (h : v < u) (hv : 2 ≤ v) (C D : ℕ) :
    jacobiSym (term u D) (term v C) = jacobiSym (term (u-v) (D+C)) (term v C) := by
  have prod : (2:ℤ)^u = 2^(u-v) * 2^v := by rw [← pow_add, Nat.sub_add_cancel h.le]
  by_cases hc : C % 2 = 0
  · apply jacobiSym.mod_left'
    refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨2^(u-v), ?_⟩)
    simp only [castTerm, hc, ite_true, prod]
    rw [show (D+C)%2 = D%2 by omega]
    split <;> ring
  · have he : jacobiSym (term u D) (term v C) =
        jacobiSym (-(term (u-v) (D+C) : ℤ)) (term v C) := by
      apply jacobiSym.mod_left'
      refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨2^(u-v), ?_⟩)
      simp only [castTerm, ite_eq_right hc, prod]
      split <;> split <;> first | omega | ring
    rw [he, jacobiSym.neg _ (oddTerm (by omega) _), ZMod.χ₄_nat_one_mod_four (plus hv hc), one_mul]

private lemma same {u C D : ℕ} (hu : 2 ≤ u) (hb : (C*u+D*u) % 2 = 1) :
    jacobiSym (term u D) (term u C) = 1 := by
  have hu' : 3 ≤ u := by
    by_contra! h
    rw [show u = 2 by omega] at hb
    omega
  have hd : C%2 ≠ D%2 := by
    intro he
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod D, he] at hb
    omega
  have key : jacobiSym ((2:ℕ)^u - 1 : ℕ) (2^u + 1) = 1 := by
    have h8 : 2^3 ∣ (2 : ℕ)^u := pow_dvd_pow _ hu'
    have hp : 1 ≤ (2:ℕ)^u := Nat.one_le_pow u 2 (by decide)
    have h : jacobiSym ((2:ℕ)^u - 1 : ℕ) (2^u + 1) = jacobiSym (-2) (2^u+1) := by
      apply jacobiSym.mod_left'
      refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨1, ?_⟩)
      rw [Nat.cast_sub hp]; push_cast; ring
    rw [h, jacobiSym.at_neg_two (by rw [Nat.odd_iff]; omega), ZMod.χ₈'_nat_eq_if_mod_eight,
      show (2^u+1)%8 = 1 by omega]
    rw [show (2^u+1)%2 = 1 by omega]
    decide
  by_cases he : D%2 = 0
  · rw [term, term, ite_eq_left he, ite_eq_right (show C%2 ≠ 0 by omega)]
    exact key
  rw [exchange hu hu hb, term, term, ite_eq_left (show C%2 = 0 by omega), ite_eq_right he]
  exact key

private lemma residue12 {v : ℕ} (hv : 2 ≤ v) :
    2^v % 12 = if v % 2 = 0 then 4 else 8 := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ v hv ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> omega

private lemma first {v C D : ℕ} (hv : 2 ≤ v) (hb : (C*1+D*v) % 2 = 1) :
    jacobiSym (term 1 D) (term v C) = if D % 2 = 0 then 1 else -1 := by
  by_cases he : D % 2 = 0
  · rw [term, ite_eq_left he, ite_eq_left he]
    exact jacobiSym.one_left _
  have hm : D % 2 = 1 := by omega
  rw [Nat.add_mod, Nat.mul_mod D, hm, one_mul, mul_one] at hb
  have h12 := residue12 hv
  have hp := Nat.two_pow_pos v
  rw [term, ite_eq_right he, ite_eq_right he, show (2:ℕ)^1 + 1 = 3 by decide,
    jacobiSym.mod_right' 3 (oddTerm (by omega) _)]
  change jacobiSym 3 (term v C % 12) = -1
  by_cases h : C % 2 = 0
  · rw [show term v C % 12 = 7 by rw [term, ite_eq_left h]; split at h12 <;> omega]
    norm_num
  rw [show term v C % 12 = 5 by rw [term, ite_eq_right h]; split at h12 <;> omega]
  norm_num


/-- At exit either the common exponent is nontrivial or the last matrix
column supplies a short Bézout relation and the exact sign. -/
def Exit (a b : ℕ) (s : ℤ) : Prop :=
  (s = 1 ∧ ∃ k, 1 < k ∧ k ∣ a ∧ k ∣ b) ∨
  ∃ B D : ℕ, 2*B ≤ a ∧ 2*D ≤ b ∧
    (a*D = b*B+1 ∨ b*B = a*D+1) ∧ s = if D%2 = 0 then 1 else -1

private theorem descent (a b u v A B C D : ℕ)
    (hu : 0 < u) (hv : 2 ≤ v) (ha : a = A*u+B*v) (hb : b = C*u+D*v)
    (ho : b%2 = 1) (hdet : A*D = B*C+1 ∨ B*C = A*D+1) :
    Exit a b (jacobiSym (term u D) (term v C)) := by
  have hh : (C*u+D*v)%2 = 1 := hb ▸ ho
  by_cases h1 : u = 1
  · subst u
    rw [first hv hh]
    right
    refine ⟨B,D,by nlinarith,by nlinarith,?_,rfl⟩
    rcases hdet with h | h
    · left; rw [ha,hb]; nlinarith
    · right; rw [ha,hb]; nlinarith
  by_cases he : u = v
  · subst u
    exact Or.inl ⟨same hv hh, v, hv, ⟨A+B,by rw [ha]; ring⟩, ⟨C+D,by rw [hb]; ring⟩⟩
  by_cases h : v < u
  · rw [subtract h hv]
    refine descent a b (u-v) v A (B+A) C (D+C) (by omega) hv ?_ ?_ ho ?_
    · rw [ha]; have := congrArg (A * ·) (Nat.sub_add_cancel h.le); nlinarith
    · rw [hb]; have := congrArg (C * ·) (Nat.sub_add_cancel h.le); nlinarith
    · rcases hdet with h'|h'
      · left; nlinarith
      · right; nlinarith
  rw [exchange (by omega) hv hh]
  exact descent a b v u B A D C (by omega) (by omega) (by rw [ha, add_comm])
    (by rw [hb, add_comm]) ho hdet.symm
termination_by (u+v, if u < v then 1 else 0)
decreasing_by all_goals first | omega | (split <;> split <;> omega)

theorem plusExit {d j : ℕ} (hd : 2 ≤ d) (hj : Odd j) :
    Exit d j (jacobiSym ((2:ℕ)^j-1 : ℕ) (2^d+1)) := by
  exact descent d j j d 0 1 1 0 hj.pos hd (by ring) (by ring) (Nat.odd_iff.mp hj) (by decide)

theorem minusExit {d j : ℕ} (hd : 2 ≤ d) (ho : Odd d) (hj : 0 < j) :
    Exit j d (jacobiSym ((2:ℕ)^j+1 : ℕ) (2^d-1)) := by
  exact descent j d j d 1 0 0 1 hj hd (by ring) (by ring) (Nat.odd_iff.mp ho) (by decide)

end Yamamura.Research.SignedEuclid

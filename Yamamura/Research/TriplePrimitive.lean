module

public import Yamamura.Research.TripleGap
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An odd primitive valuation at every mixed index 3 q^a with q ≥ 5 prime

The gap theorem applies to consecutive powers of q. The ratio in that
theorem is a single cyclotomic value, and neither prime in the index
can occur in it. -/

public section
namespace Yamamura.Research.TripleGap
open Polynomial

variable {q : ℕ}

private def value (t : ℕ) : ℕ := (2^t)^2 + 1 - 2^t

private theorem value_cast (t : ℕ) :
    (value t : ℤ) = 2^(2*t) - 2^t + 1 := by
  have h : 2^t ≤ (2^t)^2 + 1 := by nlinarith [Nat.one_le_pow t 2 (by decide)]
  rw [value, Nat.cast_sub h, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 2 t, pow_mul]
  ring

private theorem value_mul (t : ℕ) : 2^(3*t) + 1 = value t * (2^t+1) := by
  apply Int.natCast_inj.mp
  push_cast
  rw [value_cast, Nat.mul_comm 3 t, Nat.mul_comm 2 t, pow_mul, pow_mul]
  ring

/-- The second-band atom Φ_{6k}(2) = Φ_{3k}(-2) for odd k. -/
noncomputable def tripleAtom (k : ℕ) : ℕ := (eval (2:ℤ) (cyclotomic (6*k) ℤ)).natAbs

private theorem expand_atom (hq : q.Prime) (j : ℕ) (x : ℤ) :
    eval x (cyclotomic (6*q^(j+1)) ℤ) = eval (x^(q^j)) (cyclotomic (6*q) ℤ) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hd : q ∣ 6*q^(j+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rw [pow_succ q (j+1), ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hq hd,
      expand_eval, ih, ← pow_mul, ← pow_succ']

private theorem not_dvd_six (hq : q.Prime) (h5 : 5 ≤ q) : ¬q ∣ 6 := by
  intro hd
  rcases hq.dvd_mul.mp (show q ∣ 2*3 from hd) with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega

private theorem ratio (hq : q.Prime) (h5 : 5 ≤ q) (j : ℕ) :
    value (q^(j+1)) = value (q^j) * tripleAtom (q^(j+1)) := by
  have h := congrArg (eval ((2:ℤ)^(q^j)))
    (cyclotomic_expand_eq_cyclotomic_mul hq (not_dvd_six hq h5) ℤ)
  rw [expand_eval, eval_mul, ← pow_mul, ← pow_succ, cyclotomic_six,
    eval_add, eval_sub, eval_pow, eval_X, eval_one,
    eval_add, eval_sub, eval_pow, eval_X, eval_one] at h
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (q^(j+1)) 2, Nat.mul_comm (q^j) 2,
    ← value_cast, ← value_cast, mul_comm] at h
  simpa only [tripleAtom, expand_atom hq, Int.natAbs_mul, Int.natAbs_natCast]
    using congrArg Int.natAbs h

private theorem cutoff {h : ℕ} (hh : 5 ≤ h) : h < 2^(h-2) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [show h+1-2=h-2+1 by omega, pow_succ]
    omega

theorem atom_nonsquare (hq : q.Prime) (h5 : 5 ≤ q) (j : ℕ) :
    ¬ IsSquare (tripleAtom (q^(j+1))) := by
  rintro ⟨v, hv⟩
  have h := ratio hq h5 j
  rw [hv, ← pow_two] at h
  have he := congrArg (Nat.cast : ℕ → ℤ) h
  rw [Nat.cast_mul, Nat.cast_pow, value_cast, value_cast] at he
  cases j with
  | zero =>
    rw [pow_zero, pow_one] at he
    have h0 : (2 : ZMod 4)^q = 0 := by
      rw [show q = 2 + (q-2) by omega, pow_add, show (2:ZMod 4)^2 = 0 by decide, zero_mul]
    have hm := congrArg (Int.cast : ℤ → ZMod 4) he
    rw [show (2:ℤ)^(2*1) - 2^1 + 1 = 3 by decide] at hm
    push_cast at hm
    rw [Nat.mul_comm 2 q, pow_mul, h0] at hm
    exact (by decide : ∀ v : ZMod 4, (0:ZMod 4)^2 - 0 + 1 ≠ 3*v^2) v hm
  | succ j =>
    let h := q^(j+1)
    have hle : q ≤ h := by
      simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ j+1 by omega)
    have ho : Odd q := hq.odd_of_ne_two (by omega)
    have hlu : q < 2^(h-2) := lt_of_le_of_lt hle (cutoff (by omega))
    have hpos : 0 < h := by omega
    have hlt : h < q^(j+1+1) := by
      rw [pow_succ q (j+1)]
      exact lt_mul_of_one_lt_right hpos hq.one_lt
    have hu : q^(j+1+1) < h * 2^(h-2) := by
      rw [pow_succ q (j+1)]
      exact Nat.mul_lt_mul_of_pos_left hlu hpos
    exact gap (by omega : 3 ≤ h) ho.pow ho.pow hlt hu he

private theorem atom_root {k r : ℕ} (hd : r ∣ tripleAtom k) :
    (cyclotomic (6*k) (ZMod r)).IsRoot (2 : ZMod r) := by
  have h := cyclotomic.eval_apply (2:ℤ) (6*k) (Int.castRingHom (ZMod r))
  rw [IsRoot.def]
  simpa only [map_ofNat] using h.trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr (Int.natCast_dvd.mpr hd))

private theorem atom_order (hq : q.Prime) (h5 : 5 ≤ q) (j : ℕ) {r : ℕ} (hr : r.Prime)
    (hd : r ∣ tripleAtom (q^(j+1))) :
    orderOf (2 : ZMod r) = 6*q^(j+1) := by
  have : Fact r.Prime := ⟨hr⟩
  have hroot := atom_root hd
  have h2 : r ≠ 2 := by
    rintro rfl
    rw [IsRoot.def, show (2 : ZMod 2) = 0 by simpa using (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2), ← coeff_zero_eq_eval_zero,
      cyclotomic_coeff_zero _ (by have := pow_pos hq.pos (j+1); omega)] at hroot
    exact one_ne_zero hroot
  have h3 : r ≠ 3 := by
    rintro rfl
    have hn : ¬3 ∣ 2*q^(j+1) := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with h|h
      · exact (by decide : ¬3 ∣ 2) h
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
          (Nat.prime_three.dvd_of_dvd_pow h)
        omega
    have : NeZero ((2*q^(j+1) : ℕ) : ZMod 3) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hn⟩
    rw [show 6*q^(j+1) = 3^1*(2*q^(j+1)) by ring,
      isRoot_cyclotomic_prime_pow_mul_iff_of_charP] at hroot
    have hl := Nat.le_of_dvd (by decide : 0 < 2) (hroot.dvd_of_pow_eq_one 2 (by decide))
    have hle : q ≤ q^(j+1) := by
      simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ j+1 by omega)
    omega
  have hq' : r ≠ q := by
    intro hrq
    subst q
    have : NeZero ((6 : ℕ) : ZMod r) :=
      ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp (not_dvd_six hr h5)⟩
    rw [mul_comm, isRoot_cyclotomic_prime_pow_mul_iff_of_charP] at hroot
    have hh := isRoot_cyclotomic_iff.mpr hroot
    rw [IsRoot.def, cyclotomic_six, eval_add, eval_sub, eval_pow, eval_X, eval_one,
      show (2 : ZMod r)^2 - 2 + 1 = ((3:ℕ) : ZMod r) by push_cast; ring] at hh
    exact h3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hh))
  have hn : ¬r ∣ 6*q^(j+1) := by
    intro h
    rcases hr.dvd_mul.mp h with h|h
    · rcases hr.dvd_mul.mp (show r ∣ 2*3 from h) with h|h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h)
    · exact hq' ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))
  have : NeZero ((6*q^(j+1) : ℕ) : ZMod r) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hn⟩
  exact (isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm

/-- All prime divisors of the atom are primitive, and some valuation is odd. -/
theorem atom_primitive (hq : q.Prime) (h5 : 5 ≤ q) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ Odd ((tripleAtom (q^(j+1))).factorization r) ∧
      orderOf (2 : ZMod r) = 6*q^(j+1) := by
  have hns := atom_nonsquare hq h5 j
  rw [Nat.isSquare_iff_even_factorization] at hns
  push Not at hns
  obtain ⟨r,hr,hv⟩ := hns
  refine ⟨r,hr,hv,atom_order hq h5 j hr ?_⟩
  by_contra h
  rw [Nat.factorization_eq_zero_of_not_dvd h, Nat.odd_iff] at hv
  contradiction

private theorem smaller {k t r : ℕ} (he : orderOf (2 : ZMod r) = 6*k)
    (ht : 0 < t) (hlt : t < 3*k) : ¬r ∣ 2^t+1 := by
  intro hd
  have h : (2 : ZMod r)^t = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hv : (2 : ZMod r)^(t*2) = 1 := by rw [pow_mul,h]; ring
  have hh := orderOf_dvd_of_pow_eq_one hv
  rw [he] at hh
  have := Nat.le_of_dvd (by omega) hh
  omega

/-- The same odd valuation survives in 2^(3k)+1, not just in the atom. -/
theorem primitive (hq : q.Prime) (h5 : 5 ≤ q) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ Odd ((2^(3*q^(j+1))+1 : ℕ).factorization r) ∧
      orderOf (2 : ZMod r) = 6*q^(j+1) := by
  obtain ⟨r,hr,hv,he⟩ := atom_primitive hq h5 j
  have hp := pow_pos hq.pos j
  have hlt : q^j < q^(j+1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right hp hq.one_lt
  have h₁ := smaller he (by omega : 0 < 3*q^j) (by omega)
  rw [value_mul] at h₁
  have h₂ := smaller he (by omega : 0 < q^(j+1)) (by omega)
  have hn : ¬r ∣ value (q^j) := fun h => h₁ (dvd_mul_of_dvd_left h _)
  have hne : value (q^j) * tripleAtom (q^(j+1)) ≠ 0 := by
    rw [← ratio hq h5]
    have hx : value (q^(j+1)) * (2^(q^(j+1))+1) ≠ 0 := by
      rw [← value_mul]
      exact Nat.succ_ne_zero _
    exact left_ne_zero_of_mul hx
  refine ⟨r,hr,?_,he⟩
  rw [value_mul, ratio hq h5, Nat.factorization_mul hne (Nat.succ_ne_zero _),
    Nat.factorization_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn,
    Nat.factorization_eq_zero_of_not_dvd h₂, zero_add, add_zero]
  exact hv

end Yamamura.Research.TripleGap

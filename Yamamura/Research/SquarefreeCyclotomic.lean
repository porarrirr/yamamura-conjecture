module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-! # Odd primitive valuations of the second-band atoms at squarefree indices

If the only odd valuation of Φ_{hp}(-2) were at the imprimitive prime p,
its squarefree part would be 3 mod 4.  Reciprocity with 2^h - 1 excludes this.
-/

public section
namespace Yamamura.Research.SquarefreeCyclotomic
open Polynomial

/-- The auxiliary integer, positive for indices above two. -/
noncomputable def atom (n : ℕ) : ℕ := (eval (-2 : ℤ) (cyclotomic n ℤ)).toNat

variable {n h p : ℕ}

lemma cast_atom (hn : 2 < n) (R : Type*) [CommRing R] :
    (atom n : R) = eval (-2 : R) (cyclotomic n R) := by
  have eq : (atom n : ℤ) = eval (-2 : ℤ) (cyclotomic n ℤ) :=
    Int.toNat_of_nonneg (cyclotomic_pos hn (-2 : ℤ)).le
  rw [← Int.cast_natCast, eq]
  simpa using (eval_intCast_map (Int.castRingHom R) (cyclotomic n ℤ) (-2)).symm

lemma atom_pos (hn : 2 < n) : 0 < atom n := by
  unfold atom
  have := cyclotomic_pos hn (-2 : ℤ)
  omega

lemma residue_four (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) :
    eval (-2 : ZMod 4) (cyclotomic n (ZMod 4)) = -1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
    obtain ⟨h,rfl⟩ := hpn
    rw [Nat.mul_comm] at hn ho hs ⊢
    have hnp := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs).symm
    have hpos : 0 < h := Nat.pos_of_mul_pos_right (by omega : 0 < h*p)
    have hlt : h < p*h := lt_mul_of_one_lt_left hpos hp.one_lt
    have hpow : (-2 : ZMod 4)^p = 0 := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hp.two_le
      rw [ht, pow_add, show (-2 : ZMod 4)^2 = 0 by decide, zero_mul]
    have he := congrArg (eval (-2 : ZMod 4))
      (cyclotomic_expand_eq_cyclotomic_mul hp hnp (ZMod 4))
    rw [expand_eval, hpow, eval_mul, ← coeff_zero_eq_eval_zero] at he
    rcases eq_or_lt_of_le (show 1 ≤ h from hpos) with heq | hgt
    · subst h
      rw [cyclotomic_one, eval_sub, eval_X, eval_one,
        show (-2 : ZMod 4)-1=1 by decide, mul_one] at he
      simpa using he.symm
    · rw [cyclotomic_coeff_zero _ hgt, ih h hlt hgt (Nat.odd_mul.mp ho).1
        (Nat.squarefree_mul_iff.mp hs).2.1, mul_neg_one] at he
      exact neg_eq_iff_eq_neg.mp he.symm

lemma mod_four (hn : 2 < n) (ho : Odd n) (hs : Squarefree n) :
    atom n % 4 = 3 := by
  have e : (atom n : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
    rw [cast_atom hn, residue_four (by omega) ho hs]
    decide
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp e

lemma root_of_dvd (hn : 2 < n) (hd : p ∣ atom n) :
    (cyclotomic n (ZMod p)).IsRoot (-2) := by
  rw [IsRoot.def, ← cast_atom hn]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

lemma imprimitive (hn : 2 < h*p) (hs : Squarefree (h*p)) (hp : p.Prime)
    (hd : p ∣ atom (h*p)) :
    IsPrimitiveRoot (-2 : ZMod p) h ∧ h ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hnz := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs).symm
  have : NeZero (h : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hnz⟩
  have hr := root_of_dvd hn hd
  rw [show h*p = p^1*h by rw [pow_one, mul_comm],
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP] at hr
  exact ⟨hr, hr.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one
    (hr.ne_zero (by rintro rfl; simp at hn)))⟩

/-- Every imprimitive prime at a squarefree index exceeds every other
prime in that index. -/
lemma largest (hn : 2 < n) (hs : Squarefree n) (hp : p.Prime)
    (hd : p ∣ atom n) (hpn : p ∣ n) {q : ℕ} (hq : q.Prime)
    (hqn : q ∣ n) (hne : q ≠ p) : q < p := by
  obtain ⟨h,he⟩ := hpn
  rw [he, Nat.mul_comm] at hn hs hd hqn
  have hle := (imprimitive hn hs hp hd).2
  have hqh := (hq.dvd_mul.mp hqn).resolve_right (fun e =>
    hne ((Nat.dvd_prime hp).mp e |>.resolve_left hq.ne_one))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (dvd_trans hqh hle)
  omega

/-- At x=-2 modulo 2^h-1 we have x^p=x and the factor Φ_h(x)
is a unit. This gives the extra congruence on Φ_{hp}(x). -/
lemma mersenne (hn : 2 < h*p) (ho : Odd h) (hs : Squarefree (h*p))
    (hp : p.Prime) (hop : Odd p) (hd : p ∣ atom (h*p)) :
    (atom (h*p) : ZMod (2^h-1)) = 1 := by
  let M := 2^h-1
  have h2 : (2 : ZMod M)^h = 1 := by
    have e : 2^h = M+1 := (Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))).symm
    have v := congrArg (fun t : ℕ => (t : ZMod M)) e
    simpa using v
  have hpow : (-2 : ZMod M)^p = -2 := by
    obtain ⟨k,hk⟩ := (imprimitive hn hs hp hd).2
    rw [hop.neg_pow, show p = h*k+1 by rw [← hk, Nat.sub_add_cancel hp.pos], pow_succ, pow_mul, h2, one_pow, one_mul]
  have hu : IsUnit (eval (-2 : ZMod M) (cyclotomic h (ZMod M))) := by
    have hv := map_dvd (evalRingHom (-2 : ZMod M))
      (cyclotomic.dvd_X_pow_sub_one h (ZMod M))
    simp only [coe_evalRingHom] at hv
    rw [eval_sub, eval_pow, eval_X, eval_one, ho.neg_pow, h2,
      show (-1 : ZMod M)-1 = -2 by ring] at hv
    refine isUnit_of_dvd_unit hv ?_
    have ho' : 0 < h := ho.pos
    have hpow' : IsUnit ((2 : ZMod M)^h) := by rw [h2]; exact isUnit_one
    exact (isUnit_of_dvd_unit (dvd_pow_self _ ho'.ne') hpow').neg
  have hnp := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs).symm
  have he := congrArg (eval (-2 : ZMod M))
      (cyclotomic_expand_eq_cyclotomic_mul hp hnp (ZMod M))
  rw [expand_eval, hpow, eval_mul] at he
  rw [cast_atom hn]
  exact hu.mul_right_cancel (he.symm.trans (one_mul _).symm)

lemma jacobi_transfer {a b : ℤ} {m : ℕ} (he : (a : ZMod m) = (b : ZMod m)) :
    jacobiSym a m = jacobiSym b m :=
  jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ _).mp he)

/-- The reciprocity obstruction at the possible imprimitive prime. -/
theorem reciprocity (hn : 3 < h*p) (ho : Odd (h*p)) (hs : Squarefree (h*p))
    (hp : p.Prime) (hd : p ∣ atom (h*p)) (hp4 : p % 4 = 3) :
    ∀ t : ℕ, t^2 * p ≠ atom (h*p) := by
  have hoh := (Nat.odd_mul.mp ho).1
  have hop := (Nat.odd_mul.mp ho).2
  have hv := (imprimitive (by omega : 2 < h*p) hs hp hd).1.pow_eq_one
  have hgt : 1 < h := by
    have hh := hoh.pos
    by_contra! hh1
    have hh' : h = 1 := by omega
    rw [hh', pow_one] at hv
    have hd3 : p ∣ 3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc
        ((3 : ℕ) : ZMod p) = 1 - (-2) := by rw [Nat.cast_ofNat]; ring
        _ = 0 := by rw [hv, sub_self]
    rw [hh', one_mul] at hn
    exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) hd3)
  let M := 2^h - 1
  have hpw : 1 ≤ 2^h := Nat.one_le_pow h 2 (by decide)
  have hm4 : M % 4 = 3 := by
    have h4 : 4 ∣ 2^h := pow_dvd_pow 2 (show 2 ≤ h by omega)
    dsimp [M]
    omega
  have hmp : (M : ZMod p) = -2 := by
    rw [hoh.neg_pow] at hv
    dsimp [M]
    rw [Nat.cast_sub hpw, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        neg_eq_iff_eq_neg.mp hv]
    ring
  have hneg : jacobiSym (-2) p = 1 := by
    have e : jacobiSym ((-2)^h) p = jacobiSym 1 p := jacobi_transfer (by simpa using hv)
    rw [jacobiSym.pow_left, jacobiSym.one_left] at e
    rcases jacobiSym.trichotomy (-2) p with h0 | h1 | h2
    · rw [h0, zero_pow hoh.pos.ne'] at e
      contradiction
    · exact h1
    · rw [h2, hoh.neg_one_pow] at e
      norm_num at e
  have hqr : jacobiSym p M = -1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hp4 hm4,
        jacobi_transfer (m := p) (a := (M : ℤ)) (b := -2) (by simpa using hmp), hneg]
  have hx : jacobiSym (atom (h*p)) M = jacobiSym 1 M := by
    apply jacobi_transfer
    simpa using mersenne (by omega : 2 < h*p) hoh hs hp hop hd
  intro t ht
  rw [← ht, Int.natCast_mul, Int.natCast_pow, jacobiSym.mul_left,
    jacobiSym.pow_left, hqr, jacobiSym.one_left] at hx
  have := sq_nonneg (jacobiSym (t : ℤ) M)
  rw [mul_neg_one] at hx
  omega

lemma part_four {a t b : ℕ} (he : t^2 * b = a) (ha : a % 4 = 3) :
    b % 4 = 3 := by
  have ht : Odd t := by
    rw [Nat.odd_iff]
    by_contra hf
    have ht' : 2 ∣ t := by omega
    have h4 : 4 ∣ a := he ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht' 2) b
    omega
  obtain ⟨k,rfl⟩ := ht
  have : a = 4 * (k*(k+1)*b) + b := by rw [← he]; ring
  omega

/-- The squarefree part of the atom has a prime outside the index.
The case 3 is genuinely exceptional, since Φ₃(-2)=3. -/
theorem primitive_odd (hn : 3 < n) (ho : Odd n) (hs : Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ Odd ((atom n).factorization p) ∧
      IsPrimitiveRoot (-2 : ZMod p) n := by
  obtain ⟨t,b,he,hb⟩ := exists_sq_mul_squarefree (atom n)
  have h4 := part_four he (mod_four (by omega : 2 < n) ho hs)
  have hbA : b ∣ atom n := ⟨t^2, by rw [← he, mul_comm]⟩
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬p ∣ n := by
    by_contra! hall
    obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
    have hpn := hall p hp hpb
    have hpd := dvd_trans hpb hbA
    have hbp : b = p := by
      obtain ⟨a,ha⟩ := hpb
      by_contra hne
      have ha1 : a ≠ 1 := by rintro rfl; simp [ha] at hne
      obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd ha1
      have hqb : q ∣ b := ha.symm ▸ dvd_mul_of_dvd_right hqa p
      have hqn := hall q hq hqb
      have hqp : q ≠ p := by
        rintro rfl
        rw [ha] at hb
        exact (hq.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hb)) hqa
      have hlt := largest (by omega : 2 < n) hs hp hpd hpn hq hqn hqp
      have hgt := largest (by omega : 2 < n) hs hq (dvd_trans hqb hbA) hqn hp hpn hqp.symm
      omega
    subst b
    obtain ⟨h,hh⟩ := hpn
    rw [hh, Nat.mul_comm p h] at hn ho hs hpd he
    exact reciprocity hn ho hs hp hpd h4 t he
  obtain ⟨p,hp,hpb,hpn⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (n : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hpn⟩
  refine ⟨p, hp, ?_, isRoot_cyclotomic_iff.mp
    (root_of_dvd (by omega : 2 < n) (dvd_trans hpb hbA))⟩
  have ht : t^2 ≠ 0 := left_ne_zero_of_mul (show t^2*b ≠ 0 by
    rw [he]; exact (atom_pos (by omega : 2 < n)).ne')
  rw [← he, Nat.factorization_mul ht hb.ne_zero, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_one_of_squarefree hb hp hpb]
  exact ⟨t.factorization p, rfl⟩

/-- All nonempty products of distinct odd squarefree indices above one
are nonsquare. A prime of order max S is absent from every earlier atom. -/
theorem independent (S : Finset ℕ) (hne : S.Nonempty)
    (hall : ∀ i ∈ S, 2 < i ∧ Odd i ∧ Squarefree i) :
    ¬IsSquare (∏ i ∈ S, atom i) := by
  let n := S.max' hne
  have hnS : n ∈ S := S.max'_mem hne
  obtain ⟨hn,ho,hs⟩ := hall n hnS
  by_cases hn3 : n = 3
  · have he : S = {n} := by
      ext i
      rw [Finset.mem_singleton]
      refine ⟨fun hi => ?_, fun e => e.symm ▸ hnS⟩
      have hlt := (hall i hi).1
      have hle : i ≤ n := S.le_max' i hi
      omega
    rw [he, Finset.prod_singleton]
    rintro ⟨t,ht⟩
    have hf := part_four (a := atom n) (t := t) (b := 1) (by rw [pow_two, mul_one, ht])
      (mod_four hn ho hs)
    contradiction
  obtain ⟨p,hp,hv,hr⟩ := primitive_odd (by omega : 3 < n) ho hs
  have hd : ∀ i ∈ S, i ≠ n → ¬p ∣ atom i := by
    intro i hi hi' hpi
    have hj := (hall i hi).1
    have he := root_of_dvd hj hpi
    have hv' := map_dvd (evalRingHom (-2 : ZMod p))
      (cyclotomic.dvd_X_pow_sub_one i (ZMod p))
    simp only [coe_evalRingHom] at hv'
    rw [IsRoot.def] at he
    rw [he, zero_dvd_iff, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hv'
    have hle := Nat.le_of_dvd (by omega : 0 < i) (hr.dvd_of_pow_eq_one i hv')
    exact hi' (le_antisymm (S.le_max' i hi) hle)
  intro hsq
  have he := Nat.isSquare_iff_even_factorization.mp hsq p hp
  rw [Nat.factorization_prod_apply (g := atom)
    (fun i h => (atom_pos (hall i h).1).ne'),
    Finset.sum_eq_single_of_mem n hnS (fun i hi hi' =>
      Nat.factorization_eq_zero_of_not_dvd (hd i hi hi'))] at he
  exact Nat.not_even_iff_odd.mpr hv he

end Yamamura.Research.SquarefreeCyclotomic

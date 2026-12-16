module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-! # Inverse Frobenius on harmonic roots

For an integer polynomial reduced in characteristic `b`, a congruence
`b*r ≡ 1` modulo the orders of the nonzero roots makes the `r`-power
map permute the entire root multiset. If 1 is absent, this determines
every resultant with a cyclotomic polynomial of prime-power index `r^(j+1)`.
-/

@[expose] public section

namespace Yamamura.Research.RamifiedSemiprime

open Polynomial

variable {K : Type*} [Field K] {b r : ℕ} [Fact b.Prime] [CharP K b]

/-- The reduction of any integer polynomial is fixed by Frobenius. -/
theorem map_frobenius_int (b : ℕ) [Fact b.Prime] [CharP K b] (P : ℤ[X]) :
    (P.map (Int.castRingHom K)).map (frobenius K b) = P.map (Int.castRingHom K) := by
  rw [map_map, RingHom.ext_int ((frobenius K b).comp (Int.castRingHom K)) (Int.castRingHom K)]

/-- Raising roots to the power `r` inverts Frobenius, including multiplicities. -/
theorem roots_map_pow (f : K[X]) (hf : f.map (frobenius K b) = f)
    (hr : ∀ x ∈ f.roots, x ^ (b*r) = x) :
    f.roots.map (fun x => x ^ r) = f.roots := by
  have hb : f.roots.map (frobenius K b) = f.roots := by
    have h := f.map_roots_le_of_injective (frobenius K b).injective
    rw [hf] at h
    exact Multiset.eq_of_le_of_card_le h (by simp)
  calc
    _ = (f.roots.map (frobenius K b)).map (fun x => x ^ r) := by rw [hb]
    _ = f.roots.map id := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun x hx => by
        simpa only [Function.comp_apply, frobenius_def, ← pow_mul, id_eq] using hr x hx
    _ = _ := Multiset.map_id _

/-- Cyclotomic values telescope over a multiset permuted by a prime power map. -/
theorem prod_eval_cyclotomic [Fact r.Prime] (s : Multiset K)
    (hr : s.map (fun x => x ^ r) = s) (h1 : 1 ∉ s) (j : ℕ) :
    (s.map fun x => eval x (cyclotomic (r^(j+1)) K)).prod = 1 := by
  have hperm (k : ℕ) : s.map (fun x => x ^ (r^k)) = s := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = (s.map (fun x => x ^ (r^k))).map (fun x => x ^ r) := by
          simp only [Multiset.map_map, Function.comp_def, pow_succ r k, pow_mul]
        _ = s := by rw [ih, hr]
  have ht (k : ℕ) : s.map (fun x => x ^ (r^k) - 1) = s.map (fun x => x - 1) := by
    simpa only [Multiset.map_map, Function.comp_def] using
      congrArg (Multiset.map fun x => x - 1) (hperm k)
  have hn : (s.map fun x => x ^ (r^j) - 1).prod ≠ 0 := by
    rw [ht]
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨x, hx, he⟩ := Multiset.mem_map.mp h
    exact h1 ((sub_eq_zero.mp he) ▸ hx)
  apply mul_right_cancel₀ hn
  rw [one_mul, ← Multiset.prod_map_mul]
  have h (x : K) : eval x (cyclotomic (r^(j+1)) K) * (x ^ (r^j) - 1) =
      x ^ (r^(j+1)) - 1 := by
    simpa only [eval_mul, eval_sub, eval_one, eval_pow, eval_X] using
      congrArg (eval x) (cyclotomic_prime_pow_mul_X_pow_sub_one K r j)
  simp only [h, ht]

/-- Exact normalized resultant, with no separability hypothesis on `f`. -/
theorem resultant_cyclotomic [Fact r.Prime] (f : K[X]) (hf : f.map (frobenius K b) = f)
    (hs : f.Splits) (h1 : f.eval 1 ≠ 0) (hr : ∀ x ∈ f.roots, x ^ (b*r) = x) (j : ℕ) :
    f.resultant (cyclotomic (r^(j+1)) K) =
      f.leadingCoeff ^ (r^(j+1)).totient := by
  have hn : 1 ∉ f.roots := fun h => h1 (isRoot_of_mem_roots h)
  rw [resultant_eq_prod_eval _ _ _ le_rfl hs,
    prod_eval_cyclotomic _ (roots_map_pow f hf hr) hn,
    mul_one, natDegree_cyclotomic]

/-- Descend the exact value to the base field, where it is a nonzero square
for odd `r`. The root-order hypothesis may be checked in any splitting field. -/
theorem resultant_square {k : Type*} [Field k] [Fact r.Prime] (φ : k →+* K)
    (P : ℤ[X]) (hodd : 2 < r) (h1 : eval 1 (P.map (Int.castRingHom K)) ≠ 0)
    (hs : (P.map (Int.castRingHom K)).Splits)
    (hr : ∀ x ∈ (P.map (Int.castRingHom K)).roots, x ^ (b*r) = x) (j : ℕ) :
    let D := (cyclotomic (r^(j+1)) k).resultant (P.map (Int.castRingHom k))
    D ≠ 0 ∧ IsSquare D := by
  let f := P.map (Int.castRingHom k)
  let d := r^(j+1)
  have hd : Even d.totient :=
    Nat.totient_even (hodd.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) r))
  have hm : f.map φ = P.map (Int.castRingHom K) := by
    unfold f
    rw [map_map, RingHom.ext_int (φ.comp (Int.castRingHom k)) (Int.castRingHom K)]
  have hne : f ≠ 0 := by
    intro h
    rw [← hm, h, Polynomial.map_zero, eval_zero] at h1
    exact h1 rfl
  have hEq : f.resultant (cyclotomic d k) = f.leadingCoeff ^ d.totient := by
    apply φ.injective
    have he := resultant_cyclotomic _ (map_frobenius_int b P) hs h1 hr j
    rw [← hm, natDegree_map_eq_of_injective φ.injective, leadingCoeff_map_of_injective
      φ.injective] at he
    rw [← resultant_map_map, map_cyclotomic, map_pow, natDegree_cyclotomic]
    rw [natDegree_cyclotomic] at he
    exact he
  change (cyclotomic d k).resultant f ≠ 0 ∧ IsSquare ((cyclotomic d k).resultant f)
  rw [resultant_comm, hEq, natDegree_cyclotomic, (hd.mul_right _).neg_one_pow, one_mul]
  exact ⟨pow_ne_zero _ (leadingCoeff_ne_zero.mpr hne), hd.isSquare_pow _⟩

end Yamamura.Research.RamifiedSemiprime

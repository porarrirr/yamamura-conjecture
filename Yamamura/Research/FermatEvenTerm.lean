module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.FermatEvenTerm

/-- In odd prime characteristic, the even binomial terms of `(1±x)^p` collapse to `2`. -/
public theorem one_add_pow_add_one_sub_pow_char {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (hpodd : Odd p) (x : R) :
    (1 + x) ^ p + (1 - x) ^ p = 2 := by
  rw [sub_eq_add_neg, add_pow_char, add_pow_char]
  rw [hpodd.neg_pow]
  ring

/-- In odd prime characteristic, the odd binomial terms collapse to `2x^p`. -/
public theorem one_add_pow_sub_one_sub_pow_char {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (hpodd : Odd p) (x : R) :
    (1 + x) ^ p - (1 - x) ^ p = 2 * x ^ p := by
  have hadd : (1 + x) ^ p = 1 + x ^ p := by
    rw [add_pow_char]
    simp
  have hsub : (1 - x) ^ p = 1 - x ^ p := by
    rw [sub_eq_add_neg, add_pow_char, hpodd.neg_pow]
    rw [sub_eq_add_neg]
    simp
  rw [hadd, hsub]
  ring

end Yamamura.Research.FermatEvenTerm

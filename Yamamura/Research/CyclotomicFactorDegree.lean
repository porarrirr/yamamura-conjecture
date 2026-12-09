module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

@[expose] public section

namespace Yamamura

open Polynomial ZMod

/-- Irreducible factors of a mod-`p` cyclotomic polynomial have degree equal to the
multiplicative order of `p` modulo the cyclotomic index. -/
theorem natDegree_irreducible_factor_cyclotomic_zmod
    (p d : ℕ) [Fact p.Prime] (hpd : ¬ p ∣ d)
    {P : (ZMod p)[X]} (hP : P ∣ cyclotomic d (ZMod p)) (hPirr : Irreducible P) :
    P.natDegree = orderOf (unitOfCoprime p ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hpd)) := by
  have hp : p.Prime := Fact.out
  have hK : Fintype.card (ZMod p) = p ^ 1 := by
    rw [pow_one]
    exact ZMod.card p
  have hn : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
  simpa using natDegree_of_dvd_cyclotomic_of_irreducible (K := ZMod p) (p := p) (f := 1) (n := d)
    hK hn hP hPirr

end Yamamura

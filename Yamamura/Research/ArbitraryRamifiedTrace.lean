module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Ring.Defs
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Yamamura.Research.ArbitraryRamifiedTrace

/-- An odd power changes no multiplicative squareclass. -/
theorem odd_power_square {G : Type*} [CommMonoid G] (a : G) (k : ℕ) :
    a^(2*k+1)=a*(a^k)^2 := by
  rw [Nat.mul_comm 2 k, pow_add, pow_mul, pow_one, mul_comm]

/-- Odd wild basis: nonidentity exponents occur in paired positions. -/
theorem wild_pair (k i : ℕ) (hi : 0<i) (hi' : i<2*k+1) :
    0<2*k+1-i ∧ 2*k+1-i<2*k+1 ∧
    i+(2*k+1-i)=2*k+1 ∧ i≠2*k+1-i := by omega

/-- One extra uniformizer flips the tame branch to exclusively pairs. -/
theorem odd_tame_pair (h i : ℕ) (hi : i<2*h) :
    2*h-1-i<2*h ∧ i+(2*h-1-i)+1=2*h ∧ i≠2*h-1-i := by omega

/-- With no extra uniformizer, the positive exponent pairs have one fixed line. -/
theorem even_tame_pair (h i : ℕ) (hi : 0<i) (hi' : i<2*h) :
    0<2*h-i ∧ 2*h-i<2*h ∧ i+(2*h-i)=2*h ∧
    (i=2*h-i ↔ i=h) := by omega

/-- Distinct coefficient indices give distinct valuations in an Eisenstein basis. -/
theorem eisenstein_index_unique (e i j u v : ℕ)
    (hi : i<e) (hj : j<e) (h : e*u+i=e*v+j) : i=j := by
  have m (a k : ℕ) (ha : a<e) : (e*k+a)%e=a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  exact (m i u hi).symm.trans ((congrArg (· % e) h).trans (m j v hj))

/-- Paired within-layer and cross-layer signs cancel when each exponent is doubled. -/
theorem sign_double {G : Type*} [Monoid G] (b : G) (hb : b^2=1) (i : ℕ) :
    b^i*b^i=1 := by
  rw [← pow_add, show i+i=2*i by omega, pow_mul, hb, one_pow]

/-- Each factor with an even scalar count is trivial. -/
theorem even_count_sign {G : Type*} [Monoid G] (b : G)
    (hb : b^2=1) (r k : ℕ) : b^(2*r*k)=1 := by
  rw [Nat.mul_assoc,pow_mul,hb,one_pow]

end Yamamura.Research.ArbitraryRamifiedTrace

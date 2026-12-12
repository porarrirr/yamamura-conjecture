import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Yamamura.Research.AdaptiveCrossSupport

/-- Splitting at a saturated gcd allocates each prime to exactly one
branch; nothing has to factor the input modulus. -/
theorem coprime_partition {p S T M : ℕ} (hp : p.Prime)
    (hM : M = S*T) (hco : S.Coprime T) (hpM : p∣M) :
    (p∣S ∧ ¬p∣T) ∨ (p∣T ∧ ¬p∣S) := by
  rw [hM] at hpM
  have hnone : ¬(p∣S ∧ p∣T) := by
    rintro ⟨hs,ht⟩
    have hd : p∣Nat.gcd S T := Nat.dvd_gcd hs ht
    rw [hco.gcd_eq_one] at hd
    have e:=Nat.dvd_one.mp hd
    exact hp.ne_one e
  rcases hp.dvd_mul.mp hpM with hs|ht
  · exact Or.inl ⟨hs, fun ht => hnone ⟨hs,ht⟩⟩
  · exact Or.inr ⟨ht, fun hs => hnone ⟨hs,ht⟩⟩

theorem same_zero_after_remainder {R : Type*} [Ring R] (a b u : R) :
    a=0 ∧ b=0 ↔ b=0 ∧ a-u*b=0 := by
  constructor
  · rintro ⟨rfl,rfl⟩
    simp
  · rintro ⟨rfl,h⟩
    simp_all

/-- The numerator merge in the harmonic Cauchy product tree. -/
theorem merge_numerators {F : Type*} [Field F] (N₁ N₂ P₁ P₂ : F)
    (h₁ : P₁≠0) (h₂ : P₂≠0) :
    N₁/P₁+N₂/P₂=(N₁*P₂+N₂*P₁)/(P₁*P₂) := by
  field_simp

theorem small_inverse_correction {R : Type*} [CommRing R] (d x z u : R)
    (h : d*x=z) (hu : u*d=1) : x=u*z := by
  calc
    x=(u*d)*x := by rw [hu,one_mul]
    _=u*z := by rw [mul_assoc,h]

/-- An upper root in a relative phase transports to the base binomial
when the phase exponent is a unit modulo q². -/
theorem transport_phase {R : Type*} [CommMonoid R] {y r : R} {q k l t : ℕ}
    (hr : r^q=1) (hy : y^q=r^k) (hkl : k*l=1+t*(q*q)) :
    ∃ z : R, z^q=r ∧ z^k=y := by
  have hyy : y^(q*q)=1 := by
    rw [pow_mul,hy,← pow_mul,Nat.mul_comm k q,pow_mul,hr,one_pow]
  refine ⟨y^l,?_,?_⟩
  · calc
      (y^l)^q = (y^q)^l := by simp only [←pow_mul,Nat.mul_comm l q]
      _ = r^(k*l) := by rw [hy,pow_mul]
      _ = r := by rw [hkl,pow_add,pow_one,Nat.mul_comm t (q*q),
          pow_mul,pow_mul,hr,one_pow,one_pow,mul_one]
  · rw [←pow_mul,Nat.mul_comm l k,hkl,pow_add,pow_one,
        Nat.mul_comm t (q*q),pow_mul,hyy,one_pow,mul_one]

/-- A nonsquare factor of the lower norm supported wholly outside
the upper norm gives an actual odd full valuation. -/
theorem private_factor_detects {G T U : ℕ} (hG : G≠0) (hT : T≠0) (hU : U≠0)
    (hGT : G.Coprime T) (hGU : G.Coprime U) (hns : ¬ IsSquare G) :
    ∃ p, p.Prime ∧ Odd (((G*T)*U).factorization p) := by
  have Hex : ∃ p, p.Prime ∧ Odd (G.factorization p) := by
    by_contra! hn
    apply hns
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    exact hn p hp
  obtain ⟨p,hp,hodd⟩ := Hex
  have hpg : p∣G := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hodd
    exact (by decide : ¬ Odd (0:ℕ)) hodd
  have ht : ¬ p∣T := (coprime_partition hp rfl hGT (hpg.trans (Nat.dvd_mul_right _ _))).elim
    (fun h => h.2) (fun h => False.elim (h.2 hpg))
  have hu : ¬ p∣U := (coprime_partition hp rfl hGU (hpg.trans (Nat.dvd_mul_right _ _))).elim
    (fun h => h.2) (fun h => False.elim (h.2 hpg))
  refine ⟨p,hp,?_⟩
  simpa [Nat.factorization_mul hG hT, Nat.factorization_mul (mul_ne_zero hG hT) hU,
    Nat.factorization_eq_zero_of_not_dvd ht,Nat.factorization_eq_zero_of_not_dvd hu] using hodd

end Yamamura.Research.AdaptiveCrossSupport

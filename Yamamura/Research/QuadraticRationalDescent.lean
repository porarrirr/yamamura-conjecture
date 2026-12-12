module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Elementary integral algebra behind the full quadratic content obstruction. -/

namespace Yamamura.Research.QuadraticRationalDescent

/-- A square norm makes this scalar a rational squareclass descent. -/
public theorem norm_square_identity {R : Type*} [CommRing R] (x y b : R)
    (h : x*y=b^2) :
    x*(x+y+2*b)=(x+b)^2 := by
  calc
    _ = x^2+x*y+2*x*b := by ring
    _ = _ := by rw [h]; ring

private theorem split_factor {q r s k : ℕ} (hq : q.Prime)
    (hc : r.Coprime s) (h : r*s=q*k^2) (hr : q ∣ r) :
    ∃ x y : ℕ, r=q*y^2 ∧ s=x^2 := by
  obtain ⟨a,ha⟩ := hr
  have ha' : a ∣ r := ⟨q,by rw [ha,Nat.mul_comm]⟩
  have hac : a.Coprime s := hc.of_dvd_left ha'
  have hap : a*s=k^2 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [ha,Nat.mul_assoc] using h)
  have hunit (m n : ℕ) (hh : m.Coprime n) : IsUnit (gcd m n) := by
    change IsUnit (Nat.gcd m n)
    rw [hh.gcd_eq_one]
    exact isUnit_one
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow (hunit a s hac) hap
  obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow (hunit s a hac.symm) (by simpa [Nat.mul_comm] using hap)
  exact ⟨x,y,by rw [ha,hy],hx⟩

/-- An odd-prime times a square, split between coprime factors. -/
public theorem coprime_split_prime_square {q r s k : ℕ} (hq : q.Prime)
    (hc : r.Coprime s) (h : r*s=q*k^2) :
    (∃ x y : ℕ, r=x^2 ∧ s=q*y^2) ∨ (∃ x y : ℕ, r=q*y^2 ∧ s=x^2) := by
  have hd : q ∣ r*s := ⟨k^2,h⟩
  rcases hq.dvd_mul.mp hd with hr | hs
  · exact Or.inr (split_factor hq hc h hr)
  · obtain ⟨x,y,h1,h2⟩ :=
      split_factor hq hc.symm (by rwa [Nat.mul_comm s r]) hs
    exact Or.inl ⟨x,y,h2,h1⟩

/-- The primitive positive element of norm a square is a square in
the integer quadratic subring: its coefficients are x²+q y² and 2xy.
The natural version uses the absolute value of the second coefficient. -/
public theorem primitive_coefficients_from_square_norm {q t v b : ℕ}
    (hq : q.Prime) (ht : Odd t) (hb : Odd b) (hv : Even v)
    (hc : t.Coprime v) (hqt : ¬q ∣ t) (hN : t^2=b^2+q*v^2) :
    ∃ x y : ℕ, t=x^2+q*y^2 ∧ v=2*x*y := by
  have htb : t.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpb
    have he : p ∣ b^2+q*v^2 := hN ▸ (dvd_pow hpt (by decide : (2:ℕ)≠0))
    have hpv := (Nat.dvd_add_iff_right (dvd_pow hpb (by decide : (2:ℕ)≠0))).mpr he
    rcases hp.dvd_mul.mp hpv with hpq | hpv'
    · exact hqt (((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq) ▸ hpt)
    · have h1 := Nat.eq_one_of_dvd_coprimes hc hpt (hp.dvd_of_dvd_pow hpv')
      exact hp.ne_one h1
  obtain ⟨r0,hr0⟩ := ht
  obtain ⟨s0,hs0⟩ := hb
  obtain ⟨a,ha⟩ := hv
  have hav : v=2*a := by omega
  have hbt : b ≤ t := by
    by_contra h
    have hh : t^2 < b^2 := Nat.pow_lt_pow_left (by omega) (by decide : (2:ℕ)≠0)
    omega
  let r := (t+b)/2
  let s := (t-b)/2
  have hsum : r+s=t := by dsimp [r,s]; omega
  have hdiff : r=s+b := by dsimp [r,s]; omega
  have hrs : r.Coprime s := by
    apply Nat.coprime_of_dvd
    intro p hp hpr hps
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes htb
      (hsum ▸ Nat.dvd_add hpr hps)
      ((Nat.dvd_add_iff_right hps).mpr (hdiff ▸ hpr)))
  have hsquare : t^2 = b^2+4*(r*s) := by
    calc
      _ = (r+s)^2 := by rw [hsum]
      _ = _ := by rw [hdiff]; ring
  have hnorm : t^2=b^2+4*(q*a^2) := by
    rw [hN,hav]
    ring
  have hprod : r*s=q*a^2 := by omega
  rcases coprime_split_prime_square hq hrs hprod with ⟨x,y,hr,hs⟩ | ⟨x,y,hr,hs⟩
  · have hxy : a=x*y := Nat.pow_left_injective (by decide : (2:ℕ)≠0)
      (Nat.eq_of_mul_eq_mul_left hq.pos (by rw [← hprod,hr,hs]; ring))
    exact ⟨x,y,by rw [← hsum,hr,hs],by rw [hav,hxy]; ring⟩
  · have hxy : a=x*y := Nat.pow_left_injective (by decide : (2:ℕ)≠0)
      (Nat.eq_of_mul_eq_mul_left hq.pos (by rw [← hprod,hr,hs]; ring))
    exact ⟨x,y,by rw [← hsum,hr,hs,Nat.add_comm],by rw [hav,hxy]; ring⟩

/-- At a split place, a collision in two distinct branches forces both
coefficients of the branch norm pencil to vanish. -/
public theorem quadratic_branch_gate {R : Type*} [CommRing R] [IsDomain R]
    (x y : R) (hn : x*y=0) (ht : x+y=0) : x=0 ∧ y=0 := by
  rcases mul_eq_zero.mp hn with hx | hy
  · exact ⟨hx,by simpa [hx] using ht⟩
  · exact ⟨by simpa [hy] using ht,hy⟩

/-- Removing the actual content prime 1907 leaves residue 7 in a
hypothetical square-compatible degree 953². -/
public theorem companion_residue_1907 {g c : ℕ}
    (h : g=1907*c) (hg : g%8=5) : c%8=7 := by
  rw [h,Nat.mul_mod] at hg
  change (3*(c%8))%8=5 at hg
  omega

end Yamamura.Research.QuadraticRationalDescent

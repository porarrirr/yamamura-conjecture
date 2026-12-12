import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

namespace Yamamura.Research.RamifiedCollisionRadicals

/-- If a subspace plus the full radical spans the whole space, restricting the
form creates no new radical directions. -/
theorem noNewRestrictedRadical
    {V R : Type*} [Add V] [AddZeroClass R]
    (B : V → V → R) (W Rad : V → Prop) (x : V)
    (hadd : ∀ y z, B x (y + z) = B x y + B x z)
    (cover : ∀ y, ∃ u v, W u ∧ Rad v ∧ y = u+v)
    (hr : ∀ y, Rad y → B x y = 0)
    (hx : ∀ y, W y → B x y = 0) :
    ∀ y, B x y = 0 := by
  intro y
  obtain ⟨u,v,hu,hv,rfl⟩ := cover y
  rw [hadd, hx u hu, hr v hv, zero_add]

theorem contactRamifiedCorank (P d k : ℕ)
    (hp : 3 ≤ P) (hd : 1 ≤ d) : 2 ≤ P*d+k-1 := by
  have h : P ≤ P*d := by
    calc P = P*1 := by simp
         _ ≤ P*d := Nat.mul_le_mul_left P hd
  omega

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 16).foldl (fun (r,b,e) _ =>
    ((if e%2=1 then r*b else r)%m, (b*b)%m, e/2))
    (1,a,k)).1

theorem anchor231Signs :
    mpow 43 36 21 = 1 ∧
    mpow 43 (43-((36*41)%43)) 21 = 42 ∧
    mpow 43 ((44-35)*(44-15)) 21 = 42 ∧
    mpow 7 5 3 = 6 := by decide

theorem anchor237Signs :
    mpow 1423 1141 711 = 1 ∧
    mpow 1423 (1423-((905*243)%1423)) 711 = 1422 ∧
    mpow 1423 ((1424-(1423-218))*(1424-(1423-369))) 711 = 1422 := by decide

end Yamamura.Research.RamifiedCollisionRadicals

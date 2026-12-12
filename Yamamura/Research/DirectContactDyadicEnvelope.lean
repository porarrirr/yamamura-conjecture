module

public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.DirectContactDyadicEnvelope

/-- Once the shifted square traces agree, the scalar contact word
has a virtual square and two short multiplicative identities. -/
theorem short_contact_word {R : Type*} [CommRing R] (p b k : R) :
    let j := p - b
    let h := -b
    let r := b^2 - p*b + k
    let x := b^2
    let s := r + x - k
    let D := s^2-4*r*x
    let N := r*h^2-s*h*j+x*j^2
    x=h^2 ∧ N=x*k ∧ D=x*((j-h)^2-4*k) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The same identities after restoring the odd scalar norm factor. -/
theorem restored_contact_word {R : Type*} [CommRing R] (w p b k : R) :
    let J := w*(p-b)
    let H := w*(-b)
    let A := w*(b^2-p*b+k)
    let X := w*b^2
    let K := w*k
    let S := A+X-K
    let D := S^2-4*A*X
    w*X=H^2 ∧ A*H^2-S*H*J+X*J^2=w*X*K ∧
      w*D=X*(J-H)^2-4*w*X*K := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> ring

end Yamamura.Research.DirectContactDyadicEnvelope

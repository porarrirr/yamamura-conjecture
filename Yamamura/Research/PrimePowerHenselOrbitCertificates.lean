module

public import Yamamura.Research.MonicListRemainder
public import Yamamura.Research.PrimePowerModularResultant
public import Yamamura.Research.PrimePowerTwoLayerPrefix
public import Yamamura.Research.BandExecutableCertificate
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.PrimePowerHenselOrbitCertificates

open Polynomial Finset MonicListRemainder
open PrimePowerModularResultant PrimePowerTwoLayerPrefix
open BandResultantCompression

variable {p : ℕ} [Fact p.Prime]

private theorem primeP : p.Prime := Fact.out

structure Orbit where
  d : ℕ
  m : ℕ
  T : ℕ
  bs : List ℕ

def Orbit.tail (o : Orbit) (K : Type*) [NatCast K] : List K :=
  o.bs.map (fun (a : ℕ) => (a:K))

noncomputable def Orbit.poly (o : Orbit) (K : Type*) [CommRing K] : K[X] :=
  polynomial (1::o.tail K)

def Orbit.highBase (o : Orbit) (p : ℕ) : ℕ := p^(o.d*1+1)

def castPrime (p : ℕ) : ZMod (p^2) →+* ZMod p := reducePrime p 2 (by decide)

def prefixPair {p : ℕ} (bs w : List (ZMod (p^2))) (first : Bool) : ℕ → List (ZMod (p^2)) × List (ZMod (p^2))
  | 0 => ([1], [if first then (p : ZMod (p^2)) else 0])
  | n+1 =>
    let pair := prefixPair (p:=p) bs w first n
    let v := remainder bs (times pair.1 w)
    (v, plus pair.2 (v.map ((coefficient p (n+1))*·)))

def prefixList (p : ℕ) (o : Orbit) (a : Fin o.d) (b : Fin p) (first : Bool) : List (ZMod (p^2)) :=
  let bs := o.tail (ZMod (p^2))
  let w := (fastLists bs (p^a.val)).1
  (prefixPair (p:=p) bs w first (p*o.m+b.val)).2

def divided {p : ℕ} (xs : List (ZMod (p^2))) : List (ZMod (p^2)) :=
  xs.map (fun x => ((x.val/p:ℕ):ZMod (p^2)))

def cell (p : ℕ) [Fact p.Prime] (o : Orbit) (a : Fin o.d) (b : Fin p) (first : Bool) : Bool :=
  let xs := prefixList p o a b first
  let V := divided (p:=p) xs
  decide (V.length≤o.d) &&
    decide (xs=V.map ((p:ZMod (p^2))*·)) &&
    decide (EuclideanResultant.eval (1::o.tail (ZMod p)) (V.map (castPrime p))≠0)

structure Certified (p : ℕ) [Fact p.Prime] (o : Orbit) where
  hd : o.bs.length=o.d
  hd0 : 0<o.d
  hodd : Odd o.d
  hm : o.d+1=o.m
  hm8 : o.m<p
  hlarge : fastLists (o.tail (ZMod (o.highBase p))) o.T=([1],[])
  hcycle : (fastLists (o.tail (ZMod (p^2))) (p^o.d)).1=[1,0]
  hband : 1::o.tail (ZMod p)=1::BandExecutableCertificate.bandTail p o.m
  hdigit : ∀ a : Fin o.d, ∀ b : Fin p, ∀ first : Bool, cell p o a b first=true

theorem poly_euclidean {K : Type*} [Field K] (l : List K) :
    polynomial l=EuclideanResultant.polynomial l := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [polynomial,EuclideanResultant.polynomial,ih]

theorem digit_coprime (o : Orbit) (hc : Certified p o) (a : Fin o.d) (b : Fin p) (first : Bool) :
    IsCoprime (o.poly (ZMod p)) (polynomial ((divided (p:=p) (prefixList p o a b first)).map (castPrime p))) := by
  have h := hc.hdigit a b first
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := h.2
  rw [EuclideanResultant.eval_correct,← poly_euclidean,← poly_euclidean] at he
  by_contra hbad
  exact (resultant_eq_zero_iff.not.mp he) ⟨Or.inl (monic_head _).ne_zero, hbad⟩

end Yamamura.Research.PrimePowerHenselOrbitCertificates

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin

namespace Yamamura.Research.ModularHarmonicCross
open Polynomial

variable {R : Type*} [CommRing R]

/-- The modular division step transports the full Bézout identity. -/
theorem coprime_remainder_step (f g t r : R[X]) (h : f = t * g + r) :
    IsCoprime f g ↔ IsCoprime g r := by
  subst f
  constructor
  · rintro ⟨a, b, H⟩
    refine ⟨a*t+b, a, ?_⟩
    rw [← H]
    ring
  · rintro ⟨a, b, H⟩
    refine ⟨b, a-b*t, ?_⟩
    rw [← H]
    ring

/-- Start the Euclidean certificate in the cyclotomic presentation, over
any coefficient ring (including an unfactored composite modulus). -/
theorem resultant_unit_of_remainder (f g t r : R[X]) (hf : f.Monic)
    (h : g = t * f + r) (hc : IsCoprime f r) :
    IsUnit (f.resultant g) := by
  exact (isUnit_resultant_iff_isCoprime hf).2
    (((coprime_remainder_step g f t r h).2 hc).symm)

/-- Once evaluation surjects onto a residue ring with the determinant
cardinality, it loses no information. This algebra is independent of
the method used to produce the root representative. -/
noncomputable def evaluationRingEquiv {S : Type*} [CommRing S] [Fintype R] [Fintype S]
    (f : R →+* S) (hs : Function.Surjective f) (hc : Fintype.card R = Fintype.card S) :
    R ≃+* S :=
  RingEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hs, hc⟩)

/-- Capping all phase exponents separately gives the same final cap
on their product's valuation. -/
theorem sum_capped_at_common_bound (l : List ℕ) (m : ℕ) :
    min m l.sum = min m (l.map (min m)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    omega

theorem prime8878411 : Nat.Prime 8878411 := by
  norm_num

example : 113^2 < 8878411 ∧ 8878411 % 113 = 1 ∧ 8878411 % (113^2) = 3956 := by
  decide

example : 61045423688865 = 8878411 * 6875715 ∧ 0 < 6875715 ∧ 6875715 < 8878411 := by
  decide

/-- Independent rational character rows after the verified small-prime screen. -/
example :
    Nat.powMod 8642 6390 12781 = 1 ∧
    Nat.powMod 8534 6390 12781 = 12780 ∧
    Nat.powMod 3292 6395 12791 = 12790 ∧
    Nat.powMod 8043 6395 12791 = 1 := by
  decide

/-- Replay the actual denominator-inverted harmonic value modulo p².
Each block checks the modular inverse of every denominator before using it.
Checkpointed evaluation keeps kernel reduction bounded. -/
private def p : Nat := 8878411
private def m : Nat := p*p
private def y : Nat := 22263803612324

private def invPrime (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, i =>
    if i = 1 then 1 else p - ((p/i) * invPrime p t (p%i)) % p

private def liftedInv (i : Nat) : Nat :=
  let a := invPrime p 48 i
  a * (m + 2 - i*a%m)%m

private def block (a len : Nat) (s : Nat × Bool) : Nat × Bool :=
  (List.range' a len).foldl (fun (s,ok) k =>
    let i := 12769-k
    let v := liftedInv i
    ((s*y + v)%m, ok && (i*v%m == 1))) s

private def checkpoints : List Nat := [0, 32618067955852, 55712821783104, 1579988552778, 44427501728738, 7074865354572, 49496213358764, 48221111083612, 59998469965987, 51563051738321, 786592571849, 35901327107396, 30891319098943, 54882297889397, 27643671241629, 46502237788604, 33974580290272, 33775137463847, 54940795377207, 69634754474748, 3773919409957, 56127361788810, 26516135613122, 8813614249181, 77280241876711, 63055318523692, 44585127291902, 48482418429060, 75789306068, 28020174130373, 38476642407768, 6406122182059, 28463751366538, 33406063367931, 14004609493058, 25716898281187, 11047953876297, 4502834101834, 31455074613436, 38492865746062, 68786540360752, 77408360355440, 34614883579824, 27023513017394, 5926814471824, 25615834801306, 284057639261, 57117505021051, 21483625002806, 66425838841247]
private def replay : Bool :=
  checkpoints.length == 50 && checkpoints.head? == some 0 &&
  ((checkpoints.zip checkpoints.tail).zipIdx).all (fun ((s,t),k) =>
    block (k*256) 256 (s,true) == (t,true)) &&
  block 12544 225 (66425838841247,true) == (64554149530275,true) &&
  (64554149530275 * y + 1)%m == 28219203671277

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem privateHarmonicHornerCertificate : replay = true := by decide

example : Nat.powMod y 113 m = 1 ∧ y % p = 7201161 ∧
    28219203671277 = p * 3178407 ∧ 0 < 3178407 ∧ 3178407 < p := by
  decide

end Yamamura.Research.ModularHarmonicCross

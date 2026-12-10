module

public import Yamamura.Research.PrivateOrderLogCut
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.PrivateOrderLogCut.Anchor

open Mathlib.Tactic.Primality

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

def root : ℕ := 160647
def erased : ℕ := 107099

def maskA : List ℕ :=
  [105883,105899,106243,106291,106307,106411,106619,106747,106907,107123,107171,
   107467,107507,107699,107747,107923,108203,108827,108907,109267,109507,109547]

def maskJ : List ℕ :=
  [105971,106451,106619,106627,106907,107123,107171,107507,107827,107923,108011,
   108179,108211,108827,109147,109379,109579,109619]

def euler (a p : ℕ) : ℕ := powMod a ((p-1)/2) p

def packet (m p : ℕ) : ℕ :=
  euler ((powMod (p-2) m p + p-1) * powMod (p-3) (p-2) p % p) p

def negative (f : ℕ → ℕ) (ps : List ℕ) : Bool :=
  ps.foldl (fun b p ↦ b ^^ (f p == p-1)) false

def unit (f : ℕ → ℕ) (ps : List ℕ) : Bool :=
  ps.all (fun p ↦ f p == 1 || f p == p-1)

theorem prime_probes (p : ℕ) (hp : p ∈ erased :: (maskA++maskJ)) : p.Prime := by
  simp [erased, maskA, maskJ] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

/-- The two lists contain probes in the true band, and omit the
singular probe. Their starting point is strictly inside Q3. -/
theorem probes_and_erasure :
    6*2^34 ≤ 4*root^2 ∧ 4*root^2 < 7*2^34 ∧
    packet root erased = 0 ∧ packet (root^2) erased = 0 ∧
    (maskA++maskJ).all (fun p ↦ decide (p ≠ erased ∧ 199 < p ∧
      2*p^2 ≤ root^2 ∧ root^2 < 3*p^2)) = true := by
  decide +kernel

/-- The composite moduli are 1 modulo 8, and every odd nuisance prime
has positive Euler character on both reduced composite moduli.
Quadratic reciprocity transfers these to the dual character products. -/
theorem nuisance_annulled :
    maskA.prod % 8 = 1 ∧ maskJ.prod % 8 = 1 ∧
    ((List.range 200).filter (fun ell ↦ 2 < ell ∧ ell.Prime)).all (fun ell ↦
      euler (maskA.prod % ell) ell == 1 &&
      euler (maskJ.prod % ell) ell == 1) = true := by
  decide +kernel

/-- The two dual masks give an invertible matrix: the first has A bit 1,
the second has A bit 0 and J bit 1. -/
theorem actual_bits :
    unit (packet root) (maskA++maskJ) = true ∧
    unit (packet (root^2)) (maskA++maskJ) = true ∧
    negative (packet root) maskA = true ∧
    negative (packet root) maskJ = false ∧
    negative (packet (root^2)) maskJ = true := by
  decide +kernel

end Yamamura.Research.PrivateOrderLogCut.Anchor

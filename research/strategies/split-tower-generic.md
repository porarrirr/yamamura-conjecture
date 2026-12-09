# Reusable Lean criterion for split shallow seeds

This follow-up to the 37-adic tower removes its special constants.
The generic construction imports the fixed target and the existing
ramified root-value tool from #309.

For a prime $p\ge3$ and a positive $m<p$ dividing $p-1$, supply
a split seed in the coefficient ring $\mathbb Z_p$: $m$ distinct
$m$th roots, a designated identity root with unit harmonic evaluation,
and for each nonidentity root a nonidentity, nonzero residue and
a nonzero harmonic evaluation modulo $p^2$. These conditions
are packaged in **SplitTowerOrbit.Seed**.
Let $s$ be the number of harmonic evaluations vanishing modulo $p$.

- **SplitTowerScalar.actual_scalar_valuation** proves the uniform
  valuation of the actual normalized scalar at each nonidentity root
  using only the harmonic seed residue modulo $p^2$.
- **SplitTowerOrbit.critical_product_valuation** proves that all
  critical roots are exhausted by the split/ramified pairs with 1
  removed and gives the normalized critical product valuation $s p^r$.
- **SplitTowerDiscriminant.discriminant_valuation** gives the exact
  additive discriminant valuation $s p^r-r(mp^r-2)$ for all $r\ge2$.
- **SplitTowerDiscriminant.nonsquare_of_even_exponent_odd_exceptional**
  proves rational discriminant nonsquareness for all $r=2k$, $k>0$,
  when $s$ is odd. This directly exposes the remaining arithmetic
  obligation: find and verify a seed with an odd number of exceptional
  lifts, not merely a vanishing leading residue.

The generic Lean theorem decides valuation parity. It does not yet
prove a normalized discriminant unit. The odd-exponent cases in #330
therefore still rely on the separately stated paper argument.

## Replaying the second uniform Lean family

For $m=81,p=2917$, the following Lean companion imports the finite
certificate of [#330](https://github.com/porarrirr/yamamura-conjecture/pull/330)
and constructs the split seed with exactly one exceptional row.
It proves nonsquareness of the actual rational discriminant for
every degree $81\cdot2917^{2k}$, $k\ge1$, not only at the seed
or for sampled degrees.

In a disposable checkout, fetch this exact source:
- Yamamura/Research/SplitSeed2917.lean at revision
  0a920f83cfff6e925fb3d80b8364006af784787c (blob
  a53a8a1dc7cfb76293852c17b5b5d16d999ea3a7).

Save the following code as Yamamura/Research/Tower2917EvenReplay.lean.
With the pinned Lean and Mathlib 4.36.0:

~~~sh
lake exe cache get
lake build Yamamura.Research.Tower2917EvenReplay
lake env leanchecker --verbose Yamamura.Research.Tower2917EvenReplay
~~~

The companion stays outside the default imports until #330 is integrated.
The exact conditional arithmetic then yields the actual discriminant
non-square theorem in the composed checkout; the odd-exponent unit
route is deliberately not inferred from the parity certificate.

~~~lean
module

public import Yamamura.Research.SplitTowerDiscriminant
public import Yamamura.Research.SplitSeed2917
import all Yamamura.Research.SplitSeed2917
import all Yamamura.Research.SplitTowerScalar
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

public noncomputable section

open Polynomial Finset
open scoped Classical

namespace Yamamura.Research.Tower2917EvenReplay

open P37SplitSeed SplitTowerScalar SplitTowerOrbit SplitSeed2917

scoped instance : Fact (Nat.Prime 2917) := ⟨prime_2917⟩

local notation "A" => ℤ_[2917]
local notation "K" => ZMod 2917
local notation "K₂" => ZMod (2917^2)

private theorem row (i : Fin 81) :
    (SplitSeed2917.lifts[i.val]! : K₂)^81=1 ∧
    (SplitSeed2917.lifts[i.val]! : K) = (5:K)^(36*i.val) ∧
    evalRow i.val = (harmonicValues[i.val]! : K₂) ∧
    harmonicValues[i.val]! % (2917^2)≠0 := by
  have h := row_certificate i.val i.isLt
  simpa only [rowOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

private theorem lift_exists (i : Fin 81) :
    ∃ w : A, w^81=1 ∧ PadicInt.toZModPow 2 w=(SplitSeed2917.lifts[i.val]! : K₂) := by
  obtain ⟨w,h1,h2⟩ := lift_unit_root (p := 2917) 81 2 (by decide) (by decide)
    (SplitSeed2917.lifts[i.val]! : A) (by rw [map_natCast,(row i).2.1]; exact pow_ne_zero _ (by decide))
    (by rw [map_pow,map_natCast]; exact (row i).1)
  exact ⟨w,h1,by simpa using h2⟩

def root (i : Fin 81) : A := (lift_exists i).choose

theorem root_pow (i : Fin 81) : (root i)^81=1 := (lift_exists i).choose_spec.1

theorem root_redPow (i : Fin 81) : PadicInt.toZModPow 2 (root i)=(SplitSeed2917.lifts[i.val]! : K₂) :=
  (lift_exists i).choose_spec.2

theorem root_red (i : Fin 81) : PadicInt.toZMod (root i)=(SplitSeed2917.lifts[i.val]! : K) := by
  rw [red_eq_of_redPow_eq (by decide : 0<2) (b := (SplitSeed2917.lifts[i.val]! : A))
    (by simpa using root_redPow i),map_natCast]

theorem root_red_injective : Function.Injective (fun i => PadicInt.toZMod (root i)) := by
  intro i j h
  apply Fin.ext
  have hi : i.val < ((List.range 81).map (fun i => ((SplitSeed2917.lifts[i]! : ℕ) : K))).length := by
    simp
  have hj : j.val < ((List.range 81).map (fun i => ((SplitSeed2917.lifts[i]! : ℕ) : K))).length := by
    simp
  apply (List.Nodup.getElem_inj_iff distinct_residue_roots (hi := hi) (hj := hj)).mp
  simpa [root_red] using h

theorem root_zero : root 0=1 := by
  have hred : PadicInt.toZMod (root 0)=1 := by rw [root_red,(row 0).2.1]; decide +kernel
  let G := ∑ j ∈ range 81, (root 0)^j
  have hu : IsUnit G := by
    apply isUnit_of_red_ne_zero
    unfold G
    simp [hred]
    decide +kernel
  have hG : G*(root 0-1)=0 := by
    rw [show G*(root 0-1)=(root 0)^81-1 from geom_sum_mul _ _,root_pow,sub_self]
  exact sub_eq_zero.mp (hu.mul_left_cancel (hG.trans (mul_zero _).symm))

theorem root_harmonic_redPow (i : Fin 81) :
    PadicInt.toZModPow 2 (SplitTowerScalar.harmonicSeed 81 (root i))=(harmonicValues[i.val]! : K₂) := by
  rw [SplitTowerScalar.harmonicSeed,map_sum,← (row i).2.2.1,evalRow]
  refine sum_congr rfl fun j hj => ?_
  have hn : ¬2917 ∣ j+1 := by
    intro hd
    have := Nat.le_of_dvd (Nat.succ_pos j) hd
    have := mem_range.mp hj
    omega
  have hv := congrArg (PadicInt.toZModPow (p := 2917) 2) (padic_nat_mul_inv hn)
  rw [map_mul,map_natCast,map_one] at hv
  rw [map_mul,map_pow,root_redPow,← ZMod.inv_eq_of_mul_eq_one _ _ _ hv]

theorem root_harmonic_red (i : Fin 81) :
    PadicInt.toZMod (SplitTowerScalar.harmonicSeed 81 (root i))=(harmonicValues[i.val]! : K) := by
  rw [red_eq_of_redPow_eq (by decide : 0<2) (b := (harmonicValues[i.val]! : A))
    (by simpa using root_harmonic_redPow i),map_natCast]

private theorem seed_unit0 : PadicInt.toZMod (SplitTowerScalar.harmonicSeed 81 (root 0)) ≠ 0 := by
  rw [root_harmonic_red]
  decide +kernel

def seed : Seed 2917 81 where
  positive := by decide
  lt := by decide
  split := by decide
  root := root
  injective := fun _ _ h => root_red_injective (congrArg PadicInt.toZMod h)
  root_pow := root_pow
  identity := 0
  identity_eq := root_zero
  identity_unit := seed_unit0
  residue_nonzero := fun i => by
    rw [root_red,(row i).2.1]
    exact pow_ne_zero _ (by decide)
  nonidentity := fun i hi h => hi (root_red_injective (h.trans (show 1=PadicInt.toZMod (root 0) by
    rw [root_zero,map_one])))
  shallow := fun i _ => by
    rw [root_harmonic_redPow,ne_eq,CharP.cast_eq_zero_iff K₂ (2917^2)]
    exact fun hd => (row i).2.2.2 (Nat.mod_eq_zero_of_dvd hd)

theorem one_exception : exceptionalCount seed = 1 := by
  unfold exceptionalCount
  have he : (univ : Finset (Fin 81)).filter
      (fun i => PadicInt.toZMod (SplitTowerScalar.harmonicSeed 81 (root i))=0) = {56} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton,root_harmonic_red,
      CharP.cast_eq_zero_iff K 2917]
    constructor
    · intro hi
      have him : i.val ∈ (List.range 81).filter (fun i => harmonicValues[i]! % 2917 == 0) := by
        simp [i.isLt,Nat.mod_eq_zero_of_dvd hi]
      rw [unique_singular_row] at him
      exact Fin.ext (by simpa using him)
    · intro hi
      subst i
      decide +kernel
  change ((univ : Finset (Fin 81)).filter
    (fun i => PadicInt.toZMod (SplitTowerScalar.harmonicSeed 81 (root i))=0)).card=1
  rw [he,card_singleton]

theorem nonsquare_even_2917 (k : ℕ) (hk : 0<k) :
    ¬ IsSquare (Yamamura.truncatedLog (81*2917^(2*k))).discr := by
  apply SplitTowerDiscriminant.nonsquare_of_even_exponent_odd_exceptional seed (by decide) k hk
  rw [one_exception]
  decide

end Yamamura.Research.Tower2917EvenReplay
~~~

## Symmetric-group replay for the 2917 even-exponent tower

In the same disposable checkout, also restore the four source blobs
from the [37-adic symmetric-group replay](p37-tower-symmetric-replay.md).
In that companion, add the import of
Yamamura.Research.Tower2917EvenReplay at the top, and append the theorem below.
The combined module checked both full symmetric-group endpoints
using only propext, Classical.choice and Quot.sound.

~~~lean
theorem yamamura_degree_81_2917_even_tower (k : ℕ) (hk : 0<k) :
    Nonempty ((truncatedLog (81*2917^(2*k))).Gal ≃* Equiv.Perm (Fin (81*2917^(2*k)))) := by
  have hpow : 2917 ≤ (2917:ℕ)^(2*k) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2917) (by omega : 1≤2*k)
  have hn : 12 ≤ 81*2917^(2*k) := by omega
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) (Tower2917EvenReplay.nonsquare_even_2917 k hk) (alternating_large hn)

#print axioms yamamura_degree_81_2917_even_tower
~~~

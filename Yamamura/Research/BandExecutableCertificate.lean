module

public import Yamamura.Research.EuclideanResultant
public import Yamamura.Research.BandResultantCompression
import Mathlib.Tactic.NormNum

/-! Proof-producing coefficient-level evaluation of the arbitrary-band
geometric witness. Unlike a Sylvester expansion, this uses binary
remainders and a Euclidean chain. -/

@[expose] public section

open Polynomial

namespace Yamamura.Research.BandExecutableCertificate

open EuclideanResultant BandResultantCompression

section Geometric
variable {K : Type*} [Field K] [DecidableEq K]

def listStep (bs : List K) (b : Bool) (z : List K × List K) : List K × List K :=
  let a := remainder 1 bs (times z.1 z.1)
  let s := remainder 1 bs (plus z.2 (times z.1 z.2))
  if b then (remainder 1 bs (times a [1,0]), remainder 1 bs (plus s a)) else (a,s)

def listFast (bs : List K) (n : ℕ) : List K × List K :=
  Nat.binaryRec (remainder 1 bs [1],[]) (fun b _ z => listStep bs b z) n

noncomputable def represent (z : List K × List K) : K[X] × K[X] :=
  (polynomial z.1,polynomial z.2)

private theorem rem_monic (bs a : List K) (hbs : 0<bs.length) :
    polynomial (remainder 1 bs a) = polynomial a %ₘ polynomial (1::bs) := by
  rw [remainder_correct 1 bs a one_ne_zero hbs,inv_one,C_1,one_mul]

private theorem represent_step (bs : List K) (b : Bool) (z : List K × List K)
    (hbs : 0<bs.length) :
    represent (listStep bs b z) = step (polynomial (1::bs)) b (represent z) := by
  cases b <;> simp [represent,listStep,step,rem_monic _ _ hbs,polynomial_times,
    polynomial_plus,polynomial]

theorem represent_fast (bs : List K) (hbs : 0<bs.length) (n : ℕ) :
    represent (listFast bs n) = fast (polynomial (1::bs)) n := by
  induction n using Nat.binaryRec' with
  | zero => simp [represent,listFast,fast,rem_monic _ _ hbs,polynomial]
  | bit b n hb ih =>
    have he : listFast bs (n.bit b) = listStep bs b (listFast bs n) := by
      unfold listFast
      exact Nat.binaryRec_eq b n (Or.inr hb)
    rw [he,represent_step _ _ _ hbs,ih,fast_bit]

end Geometric

section Harmonic
variable {p : ℕ} [Fact p.Prime]

/-- The reciprocals of 1 through m in descending coefficient order. -/
def harmonicEntries (p m : ℕ) [Fact p.Prime] : List (ZMod p) :=
  (List.range m).reverse.map (fun j => ((j+1 : ℕ) : ZMod p)⁻¹)

@[simp] theorem harmonicEntries_length (m : ℕ) :
    (harmonicEntries p m).length=m := by simp [harmonicEntries]

theorem polynomial_harmonicEntries (m : ℕ) :
    polynomial (harmonicEntries p m) =
      ∑ j ∈ Finset.range m, C (((j+1 : ℕ) : ZMod p)⁻¹)*X^j := by
  induction m with
  | zero => simp [harmonicEntries]
  | succ m ih =>
    have he : harmonicEntries p (m+1) = (((m+1 : ℕ) : ZMod p)⁻¹) :: harmonicEntries p m := by
      simp [harmonicEntries,List.range_succ]
    rw [he,polynomial,harmonicEntries_length,ih,Finset.sum_range_succ,add_comm]

/-- The known monic leading coefficient is supplied without computation. -/
def bandTail (p m : ℕ) [Fact p.Prime] : List (ZMod p) :=
  (harmonicEntries p (m-1)).map ((m : ZMod p) * ·)

@[simp] theorem bandTail_length (m : ℕ) : (bandTail p m).length=m-1 := by
  simp [bandTail]

theorem polynomial_band (m : ℕ) (hm : 0<m) (hmp : m<p) :
    polynomial (1::bandTail p m) = monicBand p m := by
  have hu : (m : ZMod p)≠0 := nonzero_natCast_of_lt hm hmp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have he : harmonicEntries p (k+1) = (((k+1 : ℕ) : ZMod p)⁻¹) :: harmonicEntries p k := by
    simp [harmonicEntries,List.range_succ]
  have h := polynomial_harmonicEntries (p := p) (k+1)
  rw [monicBand,← h,he,← polynomial_map_mul,List.map_cons]
  rw [show ((↑(k+1) : ZMod p) * ((k+1 : ℕ) : ZMod p)⁻¹)=1 from mul_inv_cancel₀ hu]
  congr

/-- Evaluate the exact monic small determinant, without constructing
the original degree-n polynomial, a degree-n Sylvester matrix or any
non-kernel arithmetic. -/
def bandResidue (p e n : ℕ) [Fact p.Prime] : ZMod p :=
  let bs := bandTail p (n/p^e)
  eval (1::bs) (listFast bs n).2

theorem bandResidue_eq (e n : ℕ) (hm : 2≤n/p^e) (hmp : n/p^e<p) :
    let m := n/p^e
    let H := monicBand p m
    bandResidue p e n = H.resultant (fast H n).2 (m-1) (m-1) := by
  dsimp only
  let m := n/p^e
  let bs := bandTail p m
  let H := monicBand p m
  have hp : polynomial (1::bs)=H := polynomial_band m (by omega) hmp
  have hbs : 0<bs.length := by simp [bs]; omega
  have hf := congrArg Prod.snd (represent_fast bs hbs n)
  change polynomial (listFast bs n).2 = (fast (polynomial (1::bs)) n).2 at hf
  rw [hp] at hf
  change eval (1::bs) (listFast bs n).2 = H.resultant (fast H n).2 (m-1) (m-1)
  rw [eval_correct,hp,hf]
  have hHd := (monicBand_monic_degree (p := p) (m := m) (by omega) hmp).2
  have hH := (monicBand_monic_degree (p := p) (m := m) (by omega) hmp).1
  have hd : (fast H n).2.natDegree ≤ m-1 := by
    have hred := fast_second_reduced H hH n
    rw [← hred,← hHd]
    exact natDegree_modByMonic_le _ hH
  let d := (fast H n).2.natDegree
  have hsum : d+(m-1-d)=m-1 := Nat.add_sub_of_le hd
  have hc : H.coeff (m-1)=1 := by rw [← hHd]; exact hH.coeff_natDegree
  have he : H.resultant (fast H n).2 (m-1) (m-1) =
      H.resultant (fast H n).2 (m-1) d := calc
    _ = H.resultant (fast H n).2 (m-1) (d+(m-1-d)) := by rw [hsum]
    _ = _ := by rw [resultant_add_right_deg _ _ _ _ _ le_rfl,hc,one_pow,one_mul]
  rw [he,hHd]

end Harmonic

end Yamamura.Research.BandExecutableCertificate

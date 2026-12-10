import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Yamamura.Research.SplitCubicModular

open Polynomial

variable {R : Type*} [CommRing R]

/-- The two binomial branches of a 3-power cyclotomic polynomial are
a valid factorization over any coefficient ring containing z. -/
theorem split_trinomial {z : R} (hz : z^2+z+1=0) (h : ℕ) :
    (X:R[X])^(2*h)+X^h+1 = (X^h-C z)*(X^h-C (-1-z)) := by
  have H : C z^2+C z+1=0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg (C : R →+* R[X]) hz
  rw [Nat.mul_comm 2 h,pow_mul,map_sub,map_neg,map_one]
  linear_combination H

theorem resultant_split_trinomial [Nontrivial R] {z : R} (hz : z^2+z+1=0)
    {h : ℕ} (hh : 0<h) (A : R[X]) :
    ((X:R[X])^(2*h)+X^h+1).resultant A =
      (X^h-C z).resultant A * (X^h-C (-1-z)).resultant A := by
  rw [split_trinomial hz h]
  let f : R[X] := X^h-C z
  let g : R[X] := X^h-C (-1-z)
  have hf : f.Monic := monic_X_pow_sub_C _ hh.ne'
  have hg : g.Monic := monic_X_pow_sub_C _ hh.ne'
  change (f*g).resultant A _ _ = _
  rw [hf.natDegree_mul hg]
  exact resultant_mul_left f g A _ le_rfl

private theorem cubic_comp {z : R} (h : ℕ) :
    ((X:R[X])^h-C z).comp (X^3) = X^(3*h)-C z := by
  simp [pow_mul]

/-- The binomial quotient of degree 3h is literally the cubic tower
used by the modular implementation, including over a composite ring. -/
noncomputable def cubicTowerEquiv (z : R) (h : ℕ) :
    AdjoinRoot ((X:R[X])^(3*h)-C z) ≃ₐ[R]
      AdjoinRoot (X^3 - C (AdjoinRoot.root ((X:R[X])^h-C z))) := by
  let f : R[X] := X^h-C z
  let g : R[X] := X^3
  exact (AdjoinRoot.algEquivOfEq R _ _ (cubic_comp (z:=z) h).symm).trans
    ((AdjoinRoot.compAlgEquiv f g).trans
     (AdjoinRoot.algEquivOfEq R _ _ (by simp [g,f])))

theorem cubicTowerEquiv_root (z : R) (h : ℕ) :
    cubicTowerEquiv z h (AdjoinRoot.root ((X:R[X])^(3*h)-C z)) =
      AdjoinRoot.root (X^3 - C (AdjoinRoot.root ((X:R[X])^h-C z))) := by
  simp [cubicTowerEquiv,AdjoinRoot.algEquivOfEq_root,AdjoinRoot.compAlgEquiv]

theorem cubic_det {a b c y : R} :
    Matrix.det !![a,y*c,y*b; b,a,y*c; c,b,a] =
      a^3+y*b^3+y^2*c^3-3*y*a*b*c := by
  rw [Matrix.det_fin_three]
  simp
  ring

private theorem cubic_monic (y : R) : ((X:R[X])^3-C y).Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem cubic_degree [Nontrivial R] (y : R) : ((X:R[X])^3-C y).natDegree=3 :=
  natDegree_X_pow_sub_C y

private noncomputable def cubicBasis [Nontrivial R] (y : R) :
    Module.Basis (Fin 3) R (AdjoinRoot ((X:R[X])^3-C y)) :=
  (AdjoinRoot.powerBasisAux' (cubic_monic y)).reindex (finCongr (cubic_degree y))

set_option maxHeartbeats 1000000 in
private theorem cubicBasis_apply [Nontrivial R] (y : R) (i : Fin 3) :
    cubicBasis y i = (AdjoinRoot.root ((X:R[X])^3-C y))^i.val := by
  rw [cubicBasis, Module.Basis.reindex_apply]
  change (AdjoinRoot.powerBasis' (cubic_monic y)).basis _ = _
  exact (AdjoinRoot.powerBasis' (cubic_monic y)).basis_eq_pow ((finCongr (cubic_degree y)).symm i)

private theorem cubic_root_pow (y : R) :
    (AdjoinRoot.root ((X:R[X])^3-C y))^3 = algebraMap R _ y := by
  have h := (AdjoinRoot.aeval_eq ((X:R[X])^3-C y)).trans
    (AdjoinRoot.mk_self (f := (X:R[X])^3-C y))
  exact sub_eq_zero.mp (by simpa only [map_sub,map_pow,aeval_X,aeval_C] using h)

/-- The exact relative cubic norm over a commutative coefficient ring,
using the monic quotient's integral power basis. -/
theorem norm_cubic [Nontrivial R] (y a b c : R) :
    let f := (X:R[X])^3-C y
    let r := AdjoinRoot.root f
    Algebra.norm R (a • (1 : AdjoinRoot f) + b • r + c • r^2) =
      a^3+y*b^3+y^2*c^3-3*y*a*b*c := by
  let f := (X:R[X])^3-C y
  let r : AdjoinRoot f := AdjoinRoot.root f
  let e := cubicBasis y
  let E (q : R) := algebraMap R (AdjoinRoot f) q
  let v : AdjoinRoot f := a • 1 + b • r + c • r^2
  change Algebra.norm R v = _
  rw [Algebra.norm_eq_matrix_det e v, ← cubic_det (y:=y)]
  congr 1
  have h0 : e 0=1 := by rw [show e 0 = r^(0:ℕ) from cubicBasis_apply y 0,pow_zero]
  have h1 : e 1=r := by rw [show e 1 = r^(1:ℕ) from cubicBasis_apply y 1,pow_one]
  have h2 : e 2=r^2 := cubicBasis_apply y 2
  have h3 : r^3 = E y := cubic_root_pow y
  have h4 : r^4 = E y*r := by rw [show (4:ℕ)=3+1 by decide,pow_add,h3,pow_one]
  have hcol0 : v*e 0 = a • e 0 + b • e 1 + c • e 2 := by simp [v,h0,h1,h2]
  have hcol1 : v*e 1 = (y*c) • e 0 + a • e 1 + b • e 2 := by
    rw [h0,h1,h2]
    change (a • (1 : AdjoinRoot f)+b • r+c • r^2)*r = _ 
    simp only [Algebra.smul_def,map_mul,mul_one,add_mul]
    change E a*r+(E b*r)*r+(E c*r^2)*r = E y*E c+E a*r+E b*r^2
    linear_combination E c*h3
  have hcol2 : v*e 2 = (y*b) • e 0 + (y*c) • e 1 + a • e 2 := by
    rw [h0,h1,h2]
    change (a • (1 : AdjoinRoot f)+b • r+c • r^2)*r^2 = _
    simp only [Algebra.smul_def,map_mul,mul_one,add_mul]
    change E a*r^2+(E b*r)*r^2+(E c*r^2)*r^2 = E y*E b+(E y*E c)*r+E a*r^2
    linear_combination E b*h3+E c*h4
  ext i j
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  change (e.repr (v*e j)) i = _
  fin_cases j
  · simp [hcol0, Matrix.cons_val']
    fin_cases i <;> simp
  · simp [hcol1, Matrix.cons_val']
    fin_cases i <;> simp
  · simp [hcol2, Matrix.cons_val']
    fin_cases i <;> simp

/-- Exact cubic descent on the binomial tower. The base ring can be a
composite quotient; no splitting field or fraction-field cancellation is
required for the descent itself. -/
theorem norm_cubicTower_expression [Nontrivial R] (z : R) {h : ℕ} (hh : 0<h) :
    let f := (X:R[X])^h-C z
    let S := AdjoinRoot f
    let y : S := AdjoinRoot.root f
    let g := X^3-C y
    let x := AdjoinRoot.root g
    let e := cubicTowerEquiv z h
    ∀ a b c : S,
      Algebra.norm R (e.symm (a • 1+b • x+c • x^2)) =
        Algebra.norm R (a^3+y*b^3+y^2*c^3-3*y*a*b*c) := by
  let f := (X:R[X])^h-C z
  let S := AdjoinRoot f
  let y : S := AdjoinRoot.root f
  let g := X^3-C y
  let x := AdjoinRoot.root g
  let e := cubicTowerEquiv z h
  change ∀ a b c : S, _ = _
  have hf : f.Monic := monic_X_pow_sub_C _ hh.ne'
  let _ : Nontrivial S := (AdjoinRoot.nontrivial_iff_of_monic hf).mpr (by
    rw [degree_eq_natDegree hf.ne_zero, natDegree_X_pow_sub_C]; exact_mod_cast hh)
  let _ : Module.Free R S := Module.Free.of_basis (AdjoinRoot.powerBasis' hf).basis
  let _ : Module.Free S (AdjoinRoot g) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' (cubic_monic y)).basis
  intro a b c
  let v : AdjoinRoot g := a • 1+b • x+c • x^2
  change Algebra.norm R (e.symm v) = Algebra.norm R (_ : S)
  rw [Algebra.norm_eq_of_algEquiv e.symm v, ← Algebra.norm_norm (S := S),
    norm_cubic y a b c]

/-- Multiplication in the monomial basis of the binomial quotient. -/
noncomputable def binomialNormMatrix (z : R) (h : ℕ) (A : R[X]) : Matrix (Fin h) (Fin h) R :=
  Matrix.of fun i j ↦ ((A*X^j.val) %ₘ (X^h-C z)).coeff i.val

set_option maxHeartbeats 1500000 in
/-- The actual determinant representing the norm of a monic binomial
quotient, in the basis used by the modular computation. -/
theorem binomial_norm_eq_det [Nontrivial R] (z : R) {h : ℕ} (hh : 0<h) (A : R[X]) :
    Algebra.norm R (AdjoinRoot.mk (X^h-C z) A) = (binomialNormMatrix z h A).det := by
  let f : R[X] := X^h-C z
  have hf : f.Monic := monic_X_pow_sub_C _ hh.ne'
  have hn : f.natDegree=h := natDegree_X_pow_sub_C z
  let e := finCongr hn
  let b := (AdjoinRoot.powerBasisAux' hf).reindex e
  rw [Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  have hbj : b j = (AdjoinRoot.mk f) ((X:R[X])^j.val) := by
    let pb := AdjoinRoot.powerBasis' hf
    have H := pb.basis_eq_pow (e.symm j)
    rw [map_pow,AdjoinRoot.mk_X]
    change ((AdjoinRoot.powerBasisAux' hf).reindex e) j = AdjoinRoot.root f ^ j.val
    rw [Module.Basis.reindex_apply]
    exact H
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change b.repr (AdjoinRoot.mk f A * b j) i = _
  rw [hbj, ← map_mul]
  simp only [b, Module.Basis.repr_reindex_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk, binomialNormMatrix, Matrix.of_apply]
  rfl

theorem binomial_matrix_map {S : Type*} [CommRing S] (φ : R →+* S)
    (z : R) {h : ℕ} (hh : 0<h) (A : R[X]) :
    φ.mapMatrix (binomialNormMatrix z h A) = binomialNormMatrix (φ z) h (A.map φ) := by
  ext i j
  change φ (((A*X^j.val) %ₘ (X^h-C z)).coeff i.val) =
    (((A.map φ)*X^j.val) %ₘ (X^h-C (φ z))).coeff i.val
  rw [← coeff_map, map_modByMonic φ (monic_X_pow_sub_C z hh.ne'),
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

/-- Reducing a binomial norm to a composite coefficient modulus is
valid before doing any of the determinant or tower arithmetic. -/
theorem binomial_norm_map {S : Type*} [CommRing S] [Nontrivial R] [Nontrivial S]
    (φ : R →+* S) (z : R) {h : ℕ} (hh : 0<h) (A : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk (X^h-C z) A)) =
      Algebra.norm S (AdjoinRoot.mk (X^h-C (φ z)) (A.map φ)) := by
  rw [binomial_norm_eq_det z hh, binomial_norm_eq_det (φ z) hh, φ.map_det,
    binomial_matrix_map φ z hh]


/-- A monic left argument gives exact resultant base change even when
the degree of the right argument drops over a composite modulus. -/
theorem monic_resultant_map {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S)
    {f : R[X]} (hf : f.Monic) (g : R[X]) :
    (f.map φ).resultant (g.map φ) = φ (f.resultant g) := by
  have hn : (g.map φ).natDegree ≤ g.natDegree := natDegree_map_le
  have hm : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  have he : (f.map φ).coeff (f.map φ).natDegree = 1 := (hf.map φ).coeff_natDegree
  have H := Polynomial.resultant_add_right_deg (f.map φ) (g.map φ)
    (f.map φ).natDegree (g.map φ).natDegree (g.natDegree - (g.map φ).natDegree) le_rfl
  rw [Nat.add_sub_of_le hn, he, one_pow, one_mul] at H
  rw [← H, hm, Polynomial.resultant_map_map]

end Yamamura.Research.SplitCubicModular

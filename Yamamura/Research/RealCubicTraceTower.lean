import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Yamamura.Research.RealCubicTraceTower

open Polynomial

variable {R : Type*} [CommRing R]

/-- Multiplication by a primitive root in the trace-coordinate model. -/
theorem advance {x t a b : R} (h : x^2-t*x+1=0) :
    (a+b*x)*x = -b+(a+t*b)*x := by
  linear_combination b*h

/-- Exact conjugate product in the quadratic extension over the trace. -/
theorem quadratic_product {x t a b : R} (h : x^2-t*x+1=0) :
    (a+b*x)*(a+b*(t-x)) = a^2+t*a*b+b^2 := by
  linear_combination -(b^2)*h

/-- The trace of a cube in the real tower uses the sparse Chebyshev cubic. -/
theorem trace_cube {x y : R} (h : x*y=1) :
    (x+y)^3-3*(x+y)=x^3+y^3 := by
  linear_combination (3*(x+y))*h

/-- For a unit pair, the trace polynomial gives the actual cyclotomic
trinomial after multiplying by the unit power x^m. -/
theorem cyclotomic_trace_relation {x y : R} (h : x*y=1) (m : ℕ) :
    x^m * ((x^m+y^m)+1)=x^(2*m)+x^m+1 := by
  have H : x^m*y^m=1 := by rw [← mul_pow,h,one_pow]
  rw [show (2*m : ℕ)=m+m by omega, pow_add]
  linear_combination H

/-- The determinant of multiplication in the basis 1,x,x² for
x³=3x+y. The expression reuses b² and uses seven ring products. -/
theorem depressed_cubic_det {a b c y : R} :
    Matrix.det !![a,y*c,y*b; b,a+3*c,3*b+y*c; c,b,a+3*c] =
      a*((a+3*c)^2-3*b^2)+y*b*(b^2-3*c*(a+c))+y^2*c^3 := by
  rw [Matrix.det_fin_three]
  simp
  ring

noncomputable def depressed (y : R) : R[X] := X^3-(C 3*X+C y)

private theorem tail_degree [Nontrivial R] (y : R) :
    (-(C 3 * X + C y)).degree < (↑(3 : ℕ) : WithBot ℕ) := by
  rw [degree_neg]
  have h : degree (C (3:R) * X) ≤ (↑(1 : ℕ) : WithBot ℕ) := degree_C_mul_X_le (3:R)
  exact (degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨h.trans_lt (by norm_num),
    degree_C_le.trans_lt (by norm_num)⟩)

private theorem depressed_monic [Nontrivial R] (y : R) : (depressed y).Monic := by
  unfold depressed
  rw [sub_eq_add_neg]
  exact monic_X_pow_add (tail_degree y)

private theorem depressed_degree [Nontrivial R] (y : R) : (depressed y).natDegree=3 := by
  unfold depressed
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  by_cases hz : (-(C 3*X+C y) : R[X])=0
  · rw [hz,natDegree_zero]; decide
  exact (natDegree_lt_iff_degree_lt hz).mpr (tail_degree y)

private noncomputable def basis [Nontrivial R] (y : R) :
    Module.Basis (Fin 3) R (AdjoinRoot (depressed y)) :=
  (AdjoinRoot.powerBasisAux' (depressed_monic y)).reindex (finCongr (depressed_degree y))

private theorem basis_apply [Nontrivial R] (y : R) (i : Fin 3) :
    basis y i = (AdjoinRoot.root (depressed y))^i.val := by
  rw [basis, Module.Basis.reindex_apply]
  change (AdjoinRoot.powerBasis' (depressed_monic y)).basis _ = _
  exact (AdjoinRoot.powerBasis' (depressed_monic y)).basis_eq_pow
    ((finCongr (depressed_degree y)).symm i)

private theorem root_cube (y : R) :
    let f := depressed y
    let x := AdjoinRoot.root f
    x^3 = algebraMap R _ 3 * x + algebraMap R _ y := by
  let f := depressed y
  let x : AdjoinRoot f := AdjoinRoot.root f
  have h := (AdjoinRoot.aeval_eq f).trans (AdjoinRoot.mk_self (f := f))
  change (aeval x) ((X:R[X])^3-(C 3*X+C y)) = 0 at h
  change x^3=algebraMap R _ 3*x+algebraMap R _ y
  exact sub_eq_zero.mp (by simpa only [map_sub,map_pow,map_add,map_mul,
    aeval_X,aeval_C] using h)

/-- Exact relative norm in the real-trace cubic tower. The coefficient ring
can be a composite quotient. -/
theorem depressed_cubic_norm [Nontrivial R] (y a b c : R) :
    let f := depressed y
    let x := AdjoinRoot.root f
    Algebra.norm R (a • (1 : AdjoinRoot f)+b • x+c • x^2) =
      a*((a+3*c)^2-3*b^2)+y*b*(b^2-3*c*(a+c))+y^2*c^3 := by
  let f := depressed y
  let x : AdjoinRoot f := AdjoinRoot.root f
  let e := basis y
  let E (r : R) := algebraMap R (AdjoinRoot f) r
  let v : AdjoinRoot f := a • 1+b • x+c • x^2
  change Algebra.norm R v = _
  rw [Algebra.norm_eq_matrix_det e v, ← depressed_cubic_det (y:=y)]
  congr 1
  have h0 : e 0=1 := by rw [show e 0 = x^(0:ℕ) from basis_apply y 0,pow_zero]
  have h1 : e 1=x := by rw [show e 1 = x^(1:ℕ) from basis_apply y 1,pow_one]
  have h2 : e 2=x^2 := basis_apply y 2
  have h3 : x^3=E 3*x+E y := root_cube y
  have h4 : x^4=E 3*x^2+E y*x := by
    rw [show (4:ℕ)=3+1 by decide,pow_add,h3,pow_one]
    ring
  have hcol0 : v*e 0 = a • e 0+b • e 1+c • e 2 := by simp [v,h0,h1,h2]
  have hcol1 : v*e 1 = (y*c) • e 0+(a+3*c) • e 1+b • e 2 := by
    rw [h0,h1,h2]
    change (a • (1 : AdjoinRoot f)+b • x+c • x^2)*x = _
    simp only [Algebra.smul_def,map_mul,map_add,mul_one,add_mul]
    change E a*x+(E b*x)*x+(E c*x^2)*x = E y*E c+(E a*x+E 3*E c*x)+E b*x^2
    linear_combination E c*h3
  have hcol2 : v*e 2 = (y*b) • e 0+(3*b+y*c) • e 1+(a+3*c) • e 2 := by
    rw [h0,h1,h2]
    change (a • (1 : AdjoinRoot f)+b • x+c • x^2)*x^2 = _
    simp only [Algebra.smul_def,map_mul,map_add,mul_one,add_mul]
    change E a*x^2+(E b*x)*x^2+(E c*x^2)*x^2 =
      E y*E b+(E 3*E b*x+E y*E c*x)+(E a*x^2+E 3*E c*x^2)
    linear_combination E b*h3+E c*h4
  ext i j
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
  change (e.repr (v*e j)) i = _
  fin_cases j
  · simp [hcol0, Matrix.cons_val']; fin_cases i <;> simp
  · simp [hcol1, Matrix.cons_val']; fin_cases i <;> simp
  · simp [hcol2, Matrix.cons_val']; fin_cases i <;> simp


/-- The cubic trace substitution induces the actual relative quotient,
not just an identity at complex points. -/
noncomputable def traceCubic : R[X] := X^3-C 3*X

noncomputable def traceTowerEquiv (f : R[X]) :
    AdjoinRoot (f.comp traceCubic) ≃ₐ[R]
      AdjoinRoot (depressed (AdjoinRoot.root f)) := by
  exact (AdjoinRoot.compAlgEquiv f traceCubic).trans
    (AdjoinRoot.algEquivOfEq R _ _ (by simp [traceCubic,depressed,sub_sub,map_ofNat]))

/-- A single descent step of the real trace resultant. No field
assumption is made on the base ring. -/
theorem real_tower_norm [Nontrivial R] (f : R[X]) (hf : f.Monic)
    (hdeg : 0<f.natDegree) :
    let S := AdjoinRoot f
    let y := AdjoinRoot.root f
    let g := depressed y
    let x := AdjoinRoot.root g
    let e := traceTowerEquiv f
    ∀ a b c : S,
      Algebra.norm R (e.symm (a • 1+b • x+c • x^2)) =
      Algebra.norm R (a*((a+3*c)^2-3*b^2)+y*b*(b^2-3*c*(a+c))+y^2*c^3) := by
  let S := AdjoinRoot f
  let y := AdjoinRoot.root f
  let g := depressed y
  let x := AdjoinRoot.root g
  let e := traceTowerEquiv f
  change ∀ a b c : S, _
  let _ : Nontrivial S := (AdjoinRoot.nontrivial_iff_of_monic hf).mpr (by
    rw [degree_eq_natDegree hf.ne_zero]
    exact_mod_cast hdeg)
  let _ : Module.Free R S := Module.Free.of_basis (AdjoinRoot.powerBasis' hf).basis
  let _ : Module.Free S (AdjoinRoot g) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' (depressed_monic y)).basis
  intro a b c
  let v : AdjoinRoot g := a • 1+b • x+c • x^2
  change Algebra.norm R (e.symm v) = Algebra.norm R (_ : S)
  rw [Algebra.norm_eq_of_algEquiv e.symm v, ← Algebra.norm_norm (S := S),
    depressed_cubic_norm y a b c]


/-- Apply the trace cubic k times. -/
noncomputable def iterTrace (k : ℕ) : R[X] :=
  match k with
  | 0 => X
  | k+1 => (iterTrace k).comp traceCubic

/-- The trace identity at arbitrary 3-power level, including the
conductor-243 case k=4. -/
theorem iterTrace_eval {x y : R} (h : x*y=1) (k : ℕ) :
    eval (x+y) (iterTrace k) = x^(3^k)+y^(3^k) := by
  induction k generalizing x y with
  | zero => simp [iterTrace]
  | succ k ih =>
    have H : x^3*y^3=1 := by rw [← mul_pow,h,one_pow]
    simp only [iterTrace,eval_comp,traceCubic,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    rw [trace_cube h, ih H]
    rw [show (3:ℕ)^(k+1) = 3*(3^k) by rw [pow_succ, Nat.mul_comm]]
    simp only [pow_mul]

theorem trace_conductor_eval {x y : R} (h : x*y=1) (k : ℕ) :
    x^(3^k) * eval (x+y) (iterTrace k+1) =
      x^(2*3^k)+x^(3^k)+1 := by
  rw [eval_add, eval_one, iterTrace_eval h]
  exact cyclotomic_trace_relation h (3^k)

noncomputable def hornerQuadratic (t : R) : List R → R × R
  | [] => (0,0)
  | c::cs => let u := hornerQuadratic t cs; (c-u.2,u.1+t*u.2)

/-- Horner folding of every coefficient into the degree-two trace model. -/
theorem hornerQuadratic_correct {x t : R} (h : x^2-t*x+1=0)
    (coeffs : List R) :
    let w := hornerQuadratic t coeffs
    w.1+w.2*x = coeffs.foldr (fun c a => c+a*x) 0 := by
  induction coeffs with
  | nil => simp [hornerQuadratic]
  | cons c cs ih =>
    simp only [hornerQuadratic, List.foldr_cons]
    rw [← ih]
    have H := advance (a:=(hornerQuadratic t cs).1) (b:=(hornerQuadratic t cs).2) h
    linear_combination -H


/-- The degrees in the real tower are exactly 1, 3, 9, ...
over a nontrivial ring, even without the domain hypothesis. -/
theorem iterTrace_monic_degree [Nontrivial R] (k : ℕ) :
    (iterTrace k : R[X]).Monic ∧ (iterTrace k : R[X]).natDegree=3^k := by
  have htail : (-(C 3*X) : R[X]).degree < (↑(3:ℕ):WithBot ℕ) := by
    rw [degree_neg]
    exact (degree_C_mul_X_le (3:R)).trans_lt (by norm_num)
  have hcm : (traceCubic : R[X]).Monic := by
    rw [traceCubic,sub_eq_add_neg]
    exact monic_X_pow_add htail
  have hcd : (traceCubic : R[X]).natDegree=3 := by
    rw [traceCubic,sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X_pow]
    by_cases hzero : (-(C 3*X) : R[X])=0
    · simp [hzero]
    · exact (natDegree_lt_iff_degree_lt hzero).mpr htail
  induction k with
  | zero => simp [iterTrace,monic_X]
  | succ k ih =>
    let p := (iterTrace k : R[X])
    let q := (traceCubic : R[X])
    have H : p.leadingCoeff*q.leadingCoeff^p.natDegree=1 := by
      rw [ih.1.leadingCoeff,hcm.leadingCoeff,one_pow,mul_one]
    have hd := natDegree_comp_eq_of_mul_ne_zero (p:=p) (q:=q)
      (by rw [H]; exact one_ne_zero)
    change (p.comp q).Monic ∧ (p.comp q).natDegree = 3^(k+1)
    constructor
    · change (p.comp q).leadingCoeff=1
      rw [← coeff_natDegree, hd, coeff_comp_degree_mul_degree (by rw [hcd]; decide), H]
    · rw [hd,ih.2,hcd,pow_succ]


/-- These trace polynomials commute with any coefficient map. -/
theorem iterTrace_map {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) :
    (iterTrace k : R[X]).map φ = (iterTrace k : S[X]) := by
  induction k with
  | zero => simp [iterTrace]
  | succ k ih => simp [iterTrace, Polynomial.map_comp, ih, traceCubic, map_ofNat]

noncomputable def realPolynomial (k : ℕ) : R[X] := iterTrace k+1

noncomputable def cycloPolynomial (k : ℕ) : R[X] :=
  X^(2*3^k)+X^(3^k)+1

private theorem cyclo_root_zero (k : ℕ) :
    let x := AdjoinRoot.root (cycloPolynomial (R:=R) k)
    x^(2*3^k)+x^(3^k)+1=0 := by
  let f := cycloPolynomial (R:=R) k
  let x := AdjoinRoot.root f
  have h := (AdjoinRoot.aeval_eq f).trans (AdjoinRoot.mk_self (f:=f))
  change (aeval x) ((X:R[X])^(2*3^k)+X^(3^k)+1)=0 at h
  simpa only [map_add,map_pow,map_one,aeval_X] using h

private theorem primitive_cycle (k : ℕ) :
    (AdjoinRoot.root (cycloPolynomial (R:=R) k))^(3*3^k)=1 := by
  let x := AdjoinRoot.root (cycloPolynomial (R:=R) k)
  have h := cyclo_root_zero (R:=R) k
  change x^(2*3^k)+x^(3^k)+1=0 at h
  rw [Nat.mul_comm 2 (3^k),pow_mul] at h
  rw [Nat.mul_comm 3 (3^k),pow_mul]
  linear_combination (x^(3^k)-1)*h

noncomputable def invCycloRoot (k : ℕ) : AdjoinRoot (cycloPolynomial (R:=R) k) :=
  (AdjoinRoot.root (cycloPolynomial k))^(3*3^k-1)

theorem cyclo_unit_pair (k : ℕ) :
    AdjoinRoot.root (cycloPolynomial (R:=R) k) * invCycloRoot k = 1 := by
  unfold invCycloRoot
  have hp : 0 < 3*3^k := by positivity
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 3*3^k)]
  exact primitive_cycle k

private theorem real_trace_annihilates (k : ℕ) :
    let f := cycloPolynomial (R:=R) k
    let x := AdjoinRoot.root f
    let y := invCycloRoot (R:=R) k
    (realPolynomial k).eval₂ (algebraMap R (AdjoinRoot f)) (x+y)=0 := by
  let f := cycloPolynomial (R:=R) k
  let x := AdjoinRoot.root f
  let y := invCycloRoot (R:=R) k
  have h : x*y=1 := cyclo_unit_pair k
  have H : x^(3^k) * eval (x+y) (iterTrace k+1)=0 :=
    (trace_conductor_eval h k).trans (cyclo_root_zero k)
  have e : y^(3^k)*x^(3^k)=1 := by rw [mul_comm,←mul_pow,h,one_pow]
  change (realPolynomial k).eval₂ (algebraMap R (AdjoinRoot f)) (x+y)=0
  rw [eval₂_eq_eval_map]
  simp only [realPolynomial,Polynomial.map_add,Polynomial.map_one,iterTrace_map]
  calc
    _ = y^(3^k)*(x^(3^k)*eval (x+y) (iterTrace k+1)) := by rw [←mul_assoc,e,one_mul]
    _ = 0 := by rw [H,mul_zero]

/-- Sending the real generator to x+x⁻¹ in the cyclotomic quotient is
well-defined over any commutative ring. -/
noncomputable def realTraceMap (k : ℕ) :
    AdjoinRoot (realPolynomial (R:=R) k) →ₐ[R] AdjoinRoot (cycloPolynomial (R:=R) k) :=
  AdjoinRoot.liftAlgHom (realPolynomial (R:=R) k)
    (Algebra.ofId R (AdjoinRoot (cycloPolynomial (R:=R) k)))
    (AdjoinRoot.root (cycloPolynomial (R:=R) k)+invCycloRoot k)
    (by simpa only [Algebra.toRingHom_ofId] using real_trace_annihilates (R:=R) k)


abbrev TraceRing (k : ℕ) := AdjoinRoot (realPolynomial (R:=R) k)

noncomputable def quadraticPolynomial (k : ℕ) : (TraceRing (R:=R) k)[X] :=
  X^2-C (AdjoinRoot.root (realPolynomial k))*X+1

abbrev QuadraticOverTrace (k : ℕ) := AdjoinRoot (quadraticPolynomial (R:=R) k)

noncomputable def traceInQuadratic (k : ℕ) : QuadraticOverTrace (R:=R) k :=
  algebraMap (TraceRing (R:=R) k) _ (AdjoinRoot.root (realPolynomial k))

private theorem quadratic_root_relation (k : ℕ) :
    let x := AdjoinRoot.root (quadraticPolynomial (R:=R) k)
    x^2-traceInQuadratic k*x+1=0 := by
  let p := quadraticPolynomial (R:=R) k
  let x := AdjoinRoot.root p
  have h := (AdjoinRoot.aeval_eq p).trans (AdjoinRoot.mk_self (f:=p))
  change (aeval x) (X^2-C (AdjoinRoot.root (realPolynomial k))*X+1)=0 at h
  simpa only [map_add,map_sub,map_pow,map_mul,map_one,aeval_X,aeval_C,
    traceInQuadratic] using h

private theorem trace_annihilates_in_quadratic (k : ℕ) :
    (realPolynomial (R:=QuadraticOverTrace (R:=R) k) k).eval (traceInQuadratic k)=0 := by
  let f := realPolynomial (R:=R) k
  let S := AdjoinRoot f
  let E := QuadraticOverTrace (R:=R) k
  have h := (AdjoinRoot.aeval_eq f).trans (AdjoinRoot.mk_self (f:=f))
  change f.eval₂ (algebraMap R S) (AdjoinRoot.root f)=0 at h
  have H := congrArg (algebraMap S E) h
  rw [hom_eval₂,map_zero,←IsScalarTower.algebraMap_eq] at H
  rw [eval₂_eq_eval_map] at H
  simpa only [f,realPolynomial,Polynomial.map_add,Polynomial.map_one,iterTrace_map,traceInQuadratic] using H

private theorem cyclo_annihilates_in_quadratic (k : ℕ) :
    let E := QuadraticOverTrace (R:=R) k
    let x := AdjoinRoot.root (quadraticPolynomial (R:=R) k)
    (cycloPolynomial k : R[X]).eval₂ (algebraMap R E) x=0 := by
  let x := AdjoinRoot.root (quadraticPolynomial (R:=R) k)
  let a := traceInQuadratic (R:=R) k
  have H : x^2-a*x+1=0 := quadratic_root_relation k
  have hx : x*(a-x)=1 := by linear_combination -H
  have HT := trace_conductor_eval hx k
  rw [show x+(a-x)=a by ring] at HT
  change x^(3^k)*eval a (realPolynomial k)=_ at HT
  rw [trace_annihilates_in_quadratic,mul_zero] at HT
  simpa only [cycloPolynomial,eval₂_add,eval₂_pow,eval₂_X,eval₂_one] using HT.symm

noncomputable def complexIntoQuadratic (k : ℕ) :
    AdjoinRoot (cycloPolynomial (R:=R) k) →ₐ[R] QuadraticOverTrace (R:=R) k :=
  AdjoinRoot.liftAlgHom (cycloPolynomial (R:=R) k)
    (Algebra.ofId R (QuadraticOverTrace (R:=R) k))
    (AdjoinRoot.root (quadraticPolynomial (R:=R) k))
    (by simpa only [Algebra.toRingHom_ofId] using cyclo_annihilates_in_quadratic (R:=R) k)

private theorem quadratic_annihilates_in_cyclo (k : ℕ) :
    (quadraticPolynomial (R:=R) k).eval₂ (realTraceMap (R:=R) k).toRingHom
      (AdjoinRoot.root (cycloPolynomial (R:=R) k))=0 := by
  let x := AdjoinRoot.root (cycloPolynomial (R:=R) k)
  let y := invCycloRoot (R:=R) k
  have ha : realTraceMap k (AdjoinRoot.root (realPolynomial (R:=R) k))=x+y := by
    unfold realTraceMap
    apply AdjoinRoot.liftAlgHom_root
  have h : x*y=1 := cyclo_unit_pair k
  simp only [quadraticPolynomial,eval₂_add,eval₂_sub,eval₂_pow,eval₂_X,
    eval₂_C,eval₂_mul,eval₂_one,AlgHom.toRingHom_eq_coe]
  change x^2-realTraceMap (R:=R) k (AdjoinRoot.root (realPolynomial (R:=R) k))*x+1=0
  rw [ha]
  linear_combination -h

noncomputable def quadraticIntoComplex (k : ℕ) :
    QuadraticOverTrace (R:=R) k →ₐ[R] AdjoinRoot (cycloPolynomial (R:=R) k) :=
  AdjoinRoot.liftAlgHom (quadraticPolynomial (R:=R) k) (realTraceMap (R:=R) k)
    (AdjoinRoot.root (cycloPolynomial (R:=R) k)) (quadratic_annihilates_in_cyclo (R:=R) k)


@[simp] theorem complexIntoQuadratic_root (k : ℕ) :
    complexIntoQuadratic k (AdjoinRoot.root (cycloPolynomial (R:=R) k)) =
      AdjoinRoot.root (quadraticPolynomial k) := by
  unfold complexIntoQuadratic
  apply AdjoinRoot.liftAlgHom_root

@[simp] theorem quadraticIntoComplex_root (k : ℕ) :
    quadraticIntoComplex k (AdjoinRoot.root (quadraticPolynomial (R:=R) k)) =
      AdjoinRoot.root (cycloPolynomial k) := by
  unfold quadraticIntoComplex
  apply AdjoinRoot.liftAlgHom_root

@[simp] theorem quadraticIntoComplex_of (k : ℕ) (u : TraceRing (R:=R) k) :
    quadraticIntoComplex k (AdjoinRoot.of (quadraticPolynomial k) u) =
      realTraceMap k u := by
  unfold quadraticIntoComplex
  apply AdjoinRoot.liftAlgHom_of

private theorem image_trace_generator (k : ℕ) :
    complexIntoQuadratic k (realTraceMap k (AdjoinRoot.root (realPolynomial (R:=R) k))) =
      traceInQuadratic k := by
  let F := cycloPolynomial (R:=R) k
  let Q := quadraticPolynomial (R:=R) k
  let x := AdjoinRoot.root Q
  let t := traceInQuadratic (R:=R) k
  let v := complexIntoQuadratic k (invCycloRoot (R:=R) k)
  have H : x^2-t*x+1=0 := quadratic_root_relation k
  have ht : x*(t-x)=1 := by linear_combination -H
  have hv : x*v=1 := by
    have h := congrArg (complexIntoQuadratic k) (cyclo_unit_pair (R:=R) k)
    simpa only [map_mul,map_one,complexIntoQuadratic_root,x,v] using h
  have he : v=t-x := by
    calc
      v = (t-x)*(x*v) := by rw [←mul_assoc,mul_comm (t-x) x,ht,one_mul]
      _ = t-x := by rw [hv,mul_one]
  have hreal : realTraceMap k (AdjoinRoot.root (realPolynomial (R:=R) k)) =
      AdjoinRoot.root F+invCycloRoot k := by unfold realTraceMap; apply AdjoinRoot.liftAlgHom_root
  rw [hreal,map_add,complexIntoQuadratic_root]
  change x+v=t
  rw [he]
  ring

/-- The cyclotomic algebra is exactly the two-step real trace / quadratic
tower, with maps defined without choosing a field or a complex root. -/
noncomputable def cycloRealEquiv (k : ℕ) :
    AdjoinRoot (cycloPolynomial (R:=R) k) ≃ₐ[R] QuadraticOverTrace (R:=R) k := by
  refine AlgEquiv.ofAlgHom (complexIntoQuadratic k) (quadraticIntoComplex k) ?_ ?_
  · apply AdjoinRoot.algHom_ext'
    · apply AdjoinRoot.algHom_ext
      change complexIntoQuadratic k
        (quadraticIntoComplex k (AdjoinRoot.of (quadraticPolynomial k)
          (AdjoinRoot.root (realPolynomial (R:=R) k)))) = traceInQuadratic k
      rw [quadraticIntoComplex_of,image_trace_generator]
    · simp only [AlgHom.comp_apply,AlgHom.id_apply,quadraticIntoComplex_root,complexIntoQuadratic_root]
  · apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply,AlgHom.id_apply,complexIntoQuadratic_root,quadraticIntoComplex_root]


private theorem quadratic_monic_degree [Nontrivial R] (t : R) :
    ((X:R[X])^2-C t*X+1).Monic ∧ ((X:R[X])^2-C t*X+1).natDegree=2 := by
  let q : R[X] := -(C t*X)+1
  have hl : q.degree < (↑(2:ℕ) : WithBot ℕ) := by
    change (-(C t*X)+1).degree < _
    have H := degree_C_mul_X_le t
    exact (degree_add_le _ _).trans_lt (max_lt_iff.mpr
      ⟨by rw [degree_neg]; exact H.trans_lt (by norm_num),by simp⟩)
  have he : (X:R[X])^2-C t*X+1=X^2+q := by dsimp [q];ring
  rw [he]
  refine ⟨monic_X_pow_add hl,?_⟩
  by_cases hz : q=0
  · simp [hz]
  have hq : q.natDegree<2 := (natDegree_lt_iff_degree_lt hz).mpr hl
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  simpa using hq

private noncomputable def quadBasis [Nontrivial R] (t : R) :
    Module.Basis (Fin 2) R (AdjoinRoot ((X:R[X])^2-C t*X+1)) :=
  (AdjoinRoot.powerBasisAux' (quadratic_monic_degree t).1).reindex
    (finCongr (quadratic_monic_degree t).2)

private theorem quadBasis_apply [Nontrivial R] (t : R) (i : Fin 2) :
    quadBasis t i = (AdjoinRoot.root ((X:R[X])^2-C t*X+1))^i.val := by
  rw [quadBasis, Module.Basis.reindex_apply]
  change (AdjoinRoot.powerBasis' (quadratic_monic_degree t).1).basis _ = _
  exact (AdjoinRoot.powerBasis' (quadratic_monic_degree t).1).basis_eq_pow
    ((finCongr (quadratic_monic_degree t).2).symm i)

/-- The quadratic step computes the norm by its two-dimensional
multiplication matrix. -/
theorem quadratic_norm [Nontrivial R] (t a b : R) :
    let f : R[X] := X^2-C t*X+1
    let x := AdjoinRoot.root f
    Algebra.norm R (a • (1 : AdjoinRoot f)+b • x)=a^2+t*a*b+b^2 := by
  let f : R[X] := X^2-C t*X+1
  let x := AdjoinRoot.root f
  let e := quadBasis t
  let E (r : R) := algebraMap R (AdjoinRoot f) r
  let v : AdjoinRoot f := a • 1+b • x
  have h0 : e 0=1 := by rw [show e 0=x^(0:ℕ) from quadBasis_apply t 0,pow_zero]
  have h1 : e 1=x := by rw [show e 1=x^(1:ℕ) from quadBasis_apply t 1,pow_one]
  have hr := (AdjoinRoot.aeval_eq f).trans (AdjoinRoot.mk_self (f:=f))
  change (aeval x) (X^2-C t*X+1)=0 at hr
  have hx : x^2-E t*x+1=0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C] using hr
  have hc0 : v*e 0=a • e 0+b • e 1 := by simp [v,h0,h1]
  have hc1 : v*e 1=(-b) • e 0+(a+t*b) • e 1 := by
    rw [h0,h1]
    change (a • (1 : AdjoinRoot f)+b • x)*x=_
    simp only [Algebra.smul_def,map_mul,map_add,map_neg,mul_one,add_mul]
    change E a*x+(E b*x)*x=-E b+(E a*x+E t*E b*x)
    linear_combination E b*hx
  change Algebra.norm R v=_
  rw [Algebra.norm_eq_matrix_det e v]
  have hm : Algebra.leftMulMatrix e v=!![a,-b;b,a+t*b] := by
    ext i j
    rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
    change (e.repr (v*e j)) i = _
    fin_cases j
    · simp [hc0,Matrix.cons_val']; fin_cases i <;> simp
    · simp [hc1,Matrix.cons_val']; fin_cases i <;> simp
  rw [hm,Matrix.det_fin_two]
  simp
  ring

private theorem real_monic_degree [Nontrivial R] (k : ℕ) :
    (realPolynomial (R:=R) k).Monic ∧ (realPolynomial (R:=R) k).natDegree=3^k := by
  obtain ⟨hm,hd⟩:=iterTrace_monic_degree (R:=R) k
  have hp : (0:ℕ)<3^k := by positivity
  have hl : (1:R[X]).degree < (iterTrace k:R[X]).degree := by
    rw [degree_one,degree_eq_natDegree hm.ne_zero,hd]
    exact_mod_cast hp
  refine ⟨hm.add_of_left hl,?_⟩
  unfold realPolynomial
  rw [natDegree_add_eq_left_of_natDegree_lt,hd]
  simp [hd]

/-- Exact algebraic transfer of the full cyclotomic norm to the
quadratic conjugate product in the half-degree trace algebra. -/
theorem conjugate_tower_norm [Nontrivial R] (k : ℕ)
    (a b : TraceRing (R:=R) k) :
    let G := realPolynomial (R:=R) k
    let Q := quadraticPolynomial (R:=R) k
    let x := AdjoinRoot.root Q
    let y := AdjoinRoot.root G
    let e := cycloRealEquiv (R:=R) k
    Algebra.norm R (e.symm (a • 1+b • x)) =
      Algebra.norm R (a^2+y*a*b+b^2) := by
  let G := realPolynomial (R:=R) k
  let S := TraceRing (R:=R) k
  let Q := quadraticPolynomial (R:=R) k
  let x := AdjoinRoot.root Q
  let y := AdjoinRoot.root G
  let e := cycloRealEquiv (R:=R) k
  have hm := real_monic_degree (R:=R) k
  let _ : Nontrivial S := (AdjoinRoot.nontrivial_iff_of_monic hm.1).mpr (by
    rw [degree_eq_natDegree hm.1.ne_zero,hm.2]
    exact_mod_cast (by positivity : (0:ℕ)<3^k))
  let _ : Module.Free R S := Module.Free.of_basis (AdjoinRoot.powerBasis' hm.1).basis
  let _ : Module.Free S (AdjoinRoot Q) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' (quadratic_monic_degree y).1).basis
  let v : AdjoinRoot Q := a • 1+b • x
  change Algebra.norm R (e.symm v)=Algebra.norm R (_ : S)
  rw [Algebra.norm_eq_of_algEquiv e.symm v, ← Algebra.norm_norm (S:=S)]
  congr 1
  exact quadratic_norm y a b


noncomputable def hornerEval {S : Type*} [CommRing S] (x : S) (coeffs : List S) : S :=
  coeffs.foldr (fun c v => c+v*x) 0

theorem hornerEval_map {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (x : S) (coeffs : List S) :
    φ (hornerEval x coeffs) = hornerEval (φ x) (coeffs.map φ) := by
  induction coeffs with
  | nil => simp [hornerEval]
  | cons c cs ih =>
    change φ (c+hornerEval x cs*x) = φ c+hornerEval (φ x) (cs.map φ)*φ x
    rw [map_add,map_mul,ih]

theorem hornerQuadratic_map {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (t : S) (coeffs : List S) :
    (φ (hornerQuadratic t coeffs).1, φ (hornerQuadratic t coeffs).2) =
      hornerQuadratic (φ t) (coeffs.map φ) := by
  induction coeffs with
  | nil => simp [hornerQuadratic]
  | cons c cs ih =>
    simp only [hornerQuadratic,List.map_cons,map_sub,map_add,map_mul]
    rw [←ih]

/-- Complete norm transfer for the evaluation of any supplied coefficient
list in the 3-power cyclotomic quotient. The numeric checks instantiate
this with the folded harmonic coefficient list. -/
theorem real_horner_norm [Nontrivial R] (k : ℕ) (coeffs : List R) :
    let F := cycloPolynomial (R:=R) k
    let G := realPolynomial (R:=R) k
    let y := AdjoinRoot.root G
    let w := hornerQuadratic y (coeffs.map (algebraMap R (TraceRing (R:=R) k)))
    Algebra.norm R (hornerEval (AdjoinRoot.root F) (coeffs.map (algebraMap R (AdjoinRoot F)))) =
      Algebra.norm R (w.1^2+y*w.1*w.2+w.2^2) := by
  let K := AdjoinRoot (cycloPolynomial (R:=R) k)
  let S := TraceRing (R:=R) k
  let E := QuadraticOverTrace (R:=R) k
  let xK : K := AdjoinRoot.root (cycloPolynomial k)
  let xE : E := AdjoinRoot.root (quadraticPolynomial k)
  let y : S := AdjoinRoot.root (realPolynomial k)
  let e := cycloRealEquiv (R:=R) k
  let φ := algebraMap S E
  let cS := coeffs.map (algebraMap R S)
  let cE := coeffs.map (algebraMap R E)
  let cK := coeffs.map (algebraMap R K)
  let w := hornerQuadratic y cS
  have hφ : φ.comp (algebraMap R S)=algebraMap R E :=
    (IsScalarTower.algebraMap_eq R S E).symm
  have hε : e.toAlgHom.toRingHom.comp (algebraMap R K)=algebraMap R E := by
    ext r
    exact e.commutes r
  have hx : e xK=xE := complexIntoQuadratic_root k
  have hq : xE^2-φ y*xE+1=0 := quadratic_root_relation k
  have ha : e (hornerEval xK cK)=hornerEval xE cE := by
    change e.toAlgHom.toRingHom (hornerEval xK cK)=_
    rw [hornerEval_map]
    change hornerEval (e xK) ((coeffs.map (algebraMap R K)).map e.toAlgHom.toRingHom)=_
    rw [hx, List.map_map]
    change hornerEval xE (coeffs.map (e.toAlgHom.toRingHom.comp (algebraMap R K)))=_
    rw [hε]
  have hw : (φ w.1,φ w.2)=hornerQuadratic (φ y) cE := by
    change (φ (hornerQuadratic y cS).1, φ (hornerQuadratic y cS).2)=_
    rw [hornerQuadratic_map]
    change hornerQuadratic (φ y) ((coeffs.map (algebraMap R S)).map φ)=_
    rw [List.map_map]
    change hornerQuadratic (φ y) (coeffs.map (φ.comp (algebraMap R S)))=_
    rw [hφ]
  have hv : φ w.1+φ w.2*xE=hornerEval xE cE := by
    have H := hornerQuadratic_correct hq cE
    change _=hornerEval xE cE at H
    rw [←hw] at H
    exact H
  have hv' : (w.1 • (1:E)+w.2 • xE)=hornerEval xE cE := by
    simpa only [Algebra.smul_def,mul_one,φ] using hv
  have he : hornerEval xK cK=e.symm (w.1 • 1+w.2 • xE) := by
    apply e.injective
    rw [e.apply_symm_apply,ha,hv']
  change Algebra.norm R (hornerEval xK cK)=Algebra.norm R (w.1^2+y*w.1*w.2+w.2^2)
  rw [he]
  exact conjugate_tower_norm k w.1 w.2


/-- The quadratic pair multiplication used by the balanced fold. -/
theorem quadratic_mul {x t a b c d : R} (h : x^2-t*x+1=0) :
    (a+b*x)*(c+d*x)=(a*c-b*d)+((a+b)*(c+d)-a*c-b*d+t*b*d)*x := by
  linear_combination (b*d)*h

/-- Splitting the coefficient list provides the same evaluation as
the sequential Horner fold. -/
theorem hornerEval_append (x : R) (a b : List R) :
    hornerEval x (a++b)=hornerEval x a+x^a.length*hornerEval x b := by
  induction a with
  | nil => simp [hornerEval]
  | cons c cs ih =>
    change c+hornerEval x (cs++b)*x =
      c+hornerEval x cs*x+x^(cs.length+1)*hornerEval x b
    rw [ih,pow_succ]
    ring

end Yamamura.Research.RealCubicTraceTower

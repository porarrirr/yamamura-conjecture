module

public import Yamamura.Research.RamifiedLogFiber
public import Yamamura.Research.RamifiedShallowSquareClass
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.RamifiedShallowSquareClass
import all Yamamura.Research.SplitTowerDiscriminant
import all Yamamura.Research.SplitTowerSquareClass
import Mathlib.Tactic

public noncomputable section

namespace Yamamura.Research.RamifiedFiberTransfer

open Polynomial Finset
open scoped NNReal Classical
open P37CriticalGeometry SplitTowerDiscriminant SplitTowerSquareClass
open SplitTowerUnitPrecision RamifiedShallowSquareClass RamifiedLogFiber
open PAdicBandReduction

variable {p : ℕ} [Fact p.Prime]
local notation "E" => PadicAlgCl p
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)
set_option maxHeartbeats 3000000

private theorem nat_val_le_one (k : ℕ) : v (k:E)≤1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (Valuation.map_add v _ _).trans (max_le ih (by simp))

def cleval (n : ℕ) (z : E) : E :=
  ((clearedTruncatedLog n).map (Int.castRingHom E)).eval z

/-- Bound the difference before passing to a quotient ring. This
is the valued-field version of the generic fibre congruence. -/
theorem eval_difference_le {e a t n : ℕ}
    (hn : p^e≤n) (hat : a+t≤e+1)
    (x y : E) (hx : v x≤1) (hy : v y≤1) (hxy : x^(p^a)=y^(p^a)) :
    v (cleval n x-cleval n y) ≤ (v P)^t := by
  unfold cleval clearedTruncatedLog
  simp only [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_C,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast,eval_add,
    eval_finsetSum,eval_C,eval_mul,eval_pow,eval_X,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,← mul_sub]
  apply Valuation.map_sum_le
  intro k hk
  have hk' := mem_range.mp hk
  by_cases h : p^a∣k+1
  · obtain ⟨j,hj⟩ := h
    rw [show x^(k+1)=y^(k+1) by rw [hj,pow_mul,pow_mul,hxy], sub_self, mul_zero,map_zero]
    exact zero_le
  · obtain ⟨j,hj⟩ := coeff_dvd_outside_fiber (Fact.out : p.Prime) hn (by omega) (by omega) hat h
    rw [hj,Nat.cast_mul,Nat.cast_pow,map_mul,map_mul,map_pow]
    have hz : v (x^(k+1)-y^(k+1))≤1 := by
      exact (Valuation.map_sub v _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx)
        (by rw [map_pow]; exact pow_le_one₀ zero_le hy))
    rw [mul_assoc]
    exact mul_le_of_le_one_right' ((mul_le_of_le_one_right' hz).trans (nat_val_le_one j))

private theorem power_indexed {m : ℕ} (hm : 0<m) {ξ : E} (hξ : IsPrimitiveRoot ξ m)
    (f : E → E) : ((geom E m).roots.map f).prod =
      ∏ i ∈ ((univ : Finset (Fin m)).erase ⟨0,hm⟩), f (ξ^i.val) := by
  have hinj : Function.Injective (fun i : Fin m => ξ^i.val) := fun a b h =>
    Fin.ext (hξ.pow_inj a.isLt b.isLt h)
  have he := geom_roots_indexed hm (univ : Finset (Fin m)) _ hinj (by simp)
    (fun i _ => by rw [← pow_mul,Nat.mul_comm,pow_mul,hξ.pow_eq_one,one_pow])
  rw [geom_product_finset hm,he,prod_image (fun i _ j _ h => hinj h)]
  apply prod_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_erase]
  have h0 : ξ^(⟨0,hm⟩ : Fin m).val=1 := by simp
  rw [← h0]
  simpa only [and_true] using (hinj.eq_iff (a := i) (b := (⟨0,hm⟩ : Fin m))).not

theorem criticalProduct_fiber_precision (m a e t : ℕ) (hm : 0<m) (hmp : ¬p∣m)
    (hn : p^e≤m*p^a) (hat : a+t≤e+1)
    (ht : ∀ z : E, z^m=1 → (v P)^t < v (cleval (m*p^a) z)) :
    let q := p^a
    let N := m*q
    let B := (cleval N (1:E))^(q-1) * (((geom E m).roots.map (cleval N)).prod)^q
    v (((geom E N).roots.map (cleval N)).prod-B) < v B := by
  dsimp only
  let q := p^a
  let N := m*q
  have hp : p.Prime := Fact.out
  have hq : 0<q := pow_pos hp.pos _
  have hc : q.Coprime m := (hp.coprime_iff_not_dvd.mpr hmp).pow_left _
  let i0 : Fin m := ⟨0,hm⟩
  let j0 : Fin q := ⟨0,hq⟩
  let _ : NeZero (m : E) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  let _ : NeZero (q : E) := ⟨Nat.cast_ne_zero.mpr hq.ne'⟩
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E m
  obtain ⟨η,hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E q
  let F (ij : Fin m × Fin q) := ξ^ij.1.val*η^ij.2.val
  let A := (univ : Finset (Fin m × Fin q)).erase (i0,j0)
  have hinj : Function.Injective F := primitive_pair_injective hξ hη hc hm
  have hN : 0<N := Nat.mul_pos hm hq
  have hpow (ij : Fin m × Fin q) : (F ij)^N=1 := by
    change (F ij)^(m*q)=1
    rw [Nat.mul_comm m q,pow_mul,primitive_pair_power hη]
    have h : ((ξ^q)^m)=1 := by
      rw [← pow_mul,Nat.mul_comm q m,pow_mul,hξ.pow_eq_one,one_pow]
    rw [← pow_mul,Nat.mul_comm ij.1.val m,pow_mul,h,one_pow]
  have hs : (geom E N).roots.toFinset=A.image F := by
    rw [geom_roots_indexed hN (univ : Finset (Fin m × Fin q)) F hinj (by simp [N])
      (fun i _ => hpow i)]
    congr 1
    have he : F (i0,j0)=1 := by simp [F,i0,j0]
    ext ij
    simp only [A,mem_filter,mem_univ,true_and,mem_erase]
    rw [← he]
    simpa only [and_true] using (hinj.eq_iff (a := ij) (b := (i0,j0))).not
  let H (i : Fin m) := cleval N (ξ^i.val)
  have hB : (∏ ij ∈ A,H ij.1) = (cleval N (1:E))^(q-1) *
      (((geom E m).roots.map (cleval N)).prod)^q := by
    rw [pair_reference hm hq H,power_indexed hm hξ]
    simp [H]
  change v (((geom E N).roots.map (cleval N)).prod-_ ) < _
  rw [geom_product_finset hN,hs,prod_image (fun i _ j _ hh => hinj hh),← hB]
  apply prod_sub_lt_of_relative
  intro ij _
  have hy : (ξ^ij.1.val)^m=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hξ.pow_eq_one,one_pow]
  have hF : (F ij)^q = (ξ^ij.1.val)^q := by rw [primitive_pair_power hη,← pow_mul,Nat.mul_comm,pow_mul]
  exact (eval_difference_le hn hat (F ij) (ξ^ij.1.val)
    (root_v_one hN.ne' (hpow ij)).le (root_v_one hm.ne' hy).le hF).trans_lt (ht _ hy)

def sourceResultant (n m : ℕ) : ℤ :=
  (geom ℤ m).resultant (clearedTruncatedLog n) (m-1) (clearedTruncatedLog n).natDegree

private theorem resultant_eval_cast (n m : ℕ) (hm : 0<m) :
    (sourceResultant n m : E) = ((geom E m).roots.map (cleval n)).prod := by
  let φ := Int.castRingHom E
  have hd : ((clearedTruncatedLog n).map φ).natDegree ≤ (clearedTruncatedLog n).natDegree :=
    natDegree_map_le
  change φ (sourceResultant n m) = _
  unfold sourceResultant cleval
  have hmap : (geom ℤ m).map φ = geom E m := by simp [geom,Polynomial.map_sum]
  rw [← resultant_map_map,hmap,← geom_natDegree (K := E) hm,
    resultant_eq_prod_eval _ _ _ hd (IsAlgClosed.splits _),
    (geom_monic (K := E) hm).leadingCoeff,one_pow,one_mul]

private theorem close_ratio (m a e t : ℕ) (hm : 0<m) (hmp : ¬p∣m)
    (hn : p^e≤m*p^a) (hat : a+t≤e+1)
    (ht : ∀ z : E, z^m=1 → (v P)^t < v (cleval (m*p^a) z)) :
    let q := p^a
    let n := m*q
    let U : ℚ_[p] := (sourceResultant n m : ℤ)
    let A : ℚ_[p] := (sourceResultant n n : ℤ)
    let H : ℚ_[p] := ((clearedTruncatedLog n).eval 1 : ℤ)
    ‖A-H^(q-1)*U^q‖ < ‖H^(q-1)*U^q‖ := by
  dsimp only
  have h := criticalProduct_fiber_precision m a e t hm hmp hn hat ht
  dsimp only at h
  have h0 : 0<m*p^a := Nat.mul_pos hm (pow_pos (Fact.out : p.Prime).pos _)
  rw [← resultant_eval_cast _ _ h0,← resultant_eval_cast _ _ hm] at h
  have hH : cleval (p:=p) (m*p^a) (1:E) = ↑((clearedTruncatedLog (m*p^a)).eval 1) := by
    unfold cleval
    rw [eval_map]
    simpa only [map_one,Int.coe_castRingHom] using (eval₂_at_apply (p:=clearedTruncatedLog (m*p^a)) (Int.castRingHom E) (1:ℤ))
  rw [hH] at h
  simp_rw [← map_intCast (algebraMap ℚ_[p] E),← map_pow (algebraMap ℚ_[p] E),
    ← map_mul (algebraMap ℚ_[p] E),← map_sub (algebraMap ℚ_[p] E)] at h
  have hh := NNReal.coe_lt_coe.mpr h
  rw [PadicAlgCl.valuation_coe,PadicAlgCl.valuation_coe,
    PadicAlgCl.norm_extends,PadicAlgCl.norm_extends] at hh
  exact hh

/-- The actual full critical resultant differs from the tame resultant
of the same polynomial by a nonzero local square. Unlike a seed of
degree m, the polynomial evaluated in the tame resultant retains all
coefficients of degree m*p^a. -/
theorem resultant_squareClass_on_fibers (m a e t : ℕ) (hm : 0<m)
    (hp3 : 3≤p) (hmp : ¬p∣m) (ha : 0<a)
    (hn : p^e≤m*p^a) (hat : a+t≤e+1)
    (ht : ∀ z : E, z^m=1 → (v P)^t < v (cleval (m*p^a) z)) :
    let n := m*p^a
    ∃ z : ℚ_[p], z ≠ 0 ∧
      (sourceResultant n n : ℚ_[p]) = z*z*(sourceResultant n m : ℚ_[p]) := by
  dsimp only
  let q := p^a
  let n := m*q
  let A : ℚ_[p] := (sourceResultant n n : ℤ)
  let U : ℚ_[p] := (sourceResultant n m : ℤ)
  let H : ℚ_[p] := ((clearedTruncatedLog n).eval 1 : ℤ)
  let B := H^(q-1)*U^q
  have hclose : ‖A-B‖ < ‖B‖ := close_ratio m a e t hm hmp hn hat ht
  have hB : B≠0 := by
    intro h
    rw [h,sub_zero,norm_zero] at hclose
    exact (not_lt_of_ge (norm_nonneg A)) hclose
  have hA : A≠0 := by
    intro h
    rw [h,zero_sub,norm_neg] at hclose
    exact (lt_irrefl _) hclose
  obtain ⟨x,hx⟩ := padic_close_quotient_square hp3 A B hclose
  have hxr := (div_eq_iff hB).mp hx
  have hx0 : x≠0 := by intro h; exact hA (by simp [h] at hxr; exact hxr)
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k,hq⟩ := hpodd.pow (n := a)
  change q=2*k+1 at hq
  have hq' : q-1=2*k := by omega
  let z := x*H^k*U^k
  have he : A=z*z*U := by
    rw [hxr]
    unfold B
    rw [hq',hq,pow_add,pow_mul,pow_mul,pow_one]
    unfold z
    ring
  have hH : H ≠ 0 := by
    intro h
    have hpow : 0<q-1 := by
      have hh := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega : 1≤a)
      change p^1≤q at hh
      simp only [pow_one] at hh
      omega
    exact hB (by simp [B,h,zero_pow hpow.ne'])
  have hU : U ≠ 0 := by
    have hq0 : q≠0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact fun h => hB (by simp [B,h,zero_pow hq0])
  exact ⟨z,mul_ne_zero (mul_ne_zero hx0 (pow_ne_zero _ hH)) (pow_ne_zero _ hU),he⟩

end Yamamura.Research.RamifiedFiberTransfer

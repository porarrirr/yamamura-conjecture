module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

namespace Yamamura.Research.SafeEdgeTwoDigit

theorem plus_edge_index (b : ℕ) :
    (2*b+1)^2 = b*(4*b+3)+(b+1) := by ring

theorem minus_edge_index (b : ℕ) :
    (2*b+1)^2 = b*(4*b+1)+(3*b+1) := by ring

theorem lead_constant_plus {F : Type*} [Field F] (b : F)
    (h : 4*(b+1)=1) : 1+(b+1)⁻¹=5 := by
  have hn : b+1 ≠ 0 := by
    intro hz
    simp [hz] at h
  have h' : (b+1)*4=1 := by simpa [mul_comm] using h
  have hi : (b+1)⁻¹=(4 : F) := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,h']
  rw [hi]; norm_num

theorem lead_constant_minus {F : Type*} [Field F] (b : F)
    (h : 4*b= -1) : 1-b⁻¹=5 := by
  have hn : b ≠ 0 := by
    intro hz
    simp [hz] at h
  have h' : b*(-4)=1 := by
    calc
      b*(-4)=-(4*b) := by ring
      _=1 := by rw [h,neg_neg]
  have hi : b⁻¹=(-4 : F) := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,h']
  rw [hi]; norm_num

theorem first_reciprocal_expansion {F : Type*} [Field F] (i y : F)
    (hi : i ≠ 0) (hiy : i+y ≠ 0) :
    (i+y)⁻¹=i⁻¹-y*i⁻¹^2+y^2*i⁻¹^2*(i+y)⁻¹ := by
  field_simp
  ring

theorem second_reciprocal_expansion {F : Type*} [Field F] (i y : F)
    (hi : i ≠ 0) (hiy : i+y ≠ 0) :
    (i+y)⁻¹=i⁻¹-y*i⁻¹^2+y^2*i⁻¹^3-y^3*i⁻¹^3*(i+y)⁻¹ := by
  field_simp
  ring

theorem plus_nonsquare_norms {F : Type*} [Field F] (z d : F)
    (hd : d ≠ 0) (hz : z^2 = -1) :
    (d-1)*(-d⁻¹-1)=d⁻¹-d ∧
      (z*d⁻¹-1)*(z*d-1)=-z*(d+d⁻¹) := by
  constructor
  · field_simp
    ring
  · calc
      (z*d⁻¹-1)*(z*d-1)=z^2+1-z*(d+d⁻¹) := by
        field_simp
        ring
      _ = _ := by rw [hz]; ring

theorem minus_nonsquare_norms {F : Type*} [CommRing F] (z d : F)
    (hz : z^2 = -1) :
    (d-1)*(-d-1) = 1-d^2 ∧
      (z*d-1)*(-z*d-1)=1+d^2 := by
  constructor
  · ring
  · calc
      (z*d-1)*(-z*d-1)=1-z^2*d^2 := by ring
      _ = _ := by rw [hz]; ring

def center {R : Type*} [CommRing R] (x y : R) : ℕ → R
  | 0 => 1
  | k+1 => center x y k+x^(k+1)+y^(k+1)

def oddGeom {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | k+1 => 1+x*oddGeom x k+x^(2*k+2)

theorem center_symm {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    center x y k=center y x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [center, ih]
    ring

theorem centered_geometric {R : Type*} [CommRing R] (x y : R)
    (hxy : x*y=1) (k : ℕ) :
    oddGeom x k=x^k*center x y k := by
  induction k with
  | zero => simp [oddGeom, center]
  | succ k ih =>
    have hp : x^(k+1)*y^(k+1)=1 := by rw [←mul_pow, hxy, one_pow]
    have hs : x^(2*k+2)=x^(k+1)*x^(k+1) := by
      rw [←pow_add]
      congr 1
      omega
    simp only [oddGeom, center, ih, hs]
    calc
      1+x*(x^k*center x y k)+x^(k+1)*x^(k+1) =
          x^(k+1)*center x y k+x^(k+1)*x^(k+1)+1 := by
        rw [pow_succ]
        ring
      _ = _ := by rw [← hp]; ring

theorem reciprocal_packet_square {R : Type*} [CommRing R] (x y : R)
    (hxy : x*y=1) (k : ℕ) :
    oddGeom x k*oddGeom y k=(center x y k)^2 := by
  rw [centered_geometric x y hxy, centered_geometric y x (by rwa [mul_comm]),
    ←center_symm x y k]
  calc
    (x^k*center x y k)*(y^k*center x y k)=(x^k*y^k)*(center x y k)^2 := by ring
    _ = _ := by rw [←mul_pow,hxy,one_pow,one_mul]

theorem safe_edge_miss_is_square : (377 : ZMod 1307)^2=973 := by
  reduce_mod_char

theorem alternate_prime_rescue :
    (3 : ZMod 7)^3 = -1 ∧
    (653 : ℕ)^2/7^6=3 ∧ 2*653-1=3*435 := by
  constructor
  · reduce_mod_char
  · decide

theorem ramified_seed_digits :
    (9 : ZMod 59)-1=8 ∧ (15 : ZMod 83)-1=14 ∧
    (55 : ZMod 167)-1=54 ∧ (105 : ZMod 227)-1=104 ∧
    (26 : ZMod 467)-1=25 ∧ (259 : ZMod 479)-1=258 := by
  repeat' constructor <;> reduce_mod_char

theorem strict_q3_tower_example :
    (239*479 : ℕ)^2=13105899361 ∧
    6*2^33 ≤ 4*13105899361 ∧ 4*13105899361 < 7*2^33 := by decide

theorem cubic_boundary_characters :
    (73 : ZMod 227)^113=1 ∧ (199 : ZMod 227)^113= -1 := by
  constructor <;> reduce_mod_char

end Yamamura.Research.SafeEdgeTwoDigit

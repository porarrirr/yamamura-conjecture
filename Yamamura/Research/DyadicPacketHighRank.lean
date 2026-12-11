module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.DyadicPacketHighRank

/-- The first differing binary digit of an orbit exponent gives the
exact half-turn in the complementary packet. -/
theorem half_turn {M : Type*} [Monoid M] (ζ w : M) (a b k : ℕ)
    (hζ : ζ^(2^(a+b))=w) (hw : w^2=1) :
    ζ^((2^a*(2*k+1))*2^b)=w := by
  calc
    _ = (ζ^(2^(a+b)))^(2*k+1) := by
      rw [← pow_mul, pow_add]
      congr 1
      ring
    _ = w := by rw [hζ,pow_add,pow_mul,hw,one_pow,pow_one,one_mul]

/-- The higher packet bits are fixed by this step. -/
theorem higher_turn {M : Type*} [Monoid M] (ζ : M) (a b k h : ℕ)
    (hζ : ζ^(2^(a+b+1))=1) :
    ζ^((2^a*k)*2^(b+1+h))=1 := by
  calc
    _ = (ζ^(2^(a+b+1)))^(k*2^h) := by
      simp only [← pow_mul,pow_add]
      congr 1
      ring
    _ = 1 := by rw [hζ,one_pow]

theorem inverse_flips {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (r x : F) (hr : r≠1) (hx : x≠0)
    (hm : quadraticChar F (-1) = -1) (hs : quadraticChar F x⁻¹=1) :
    quadraticChar F ((x⁻¹-1)/(r-1)) = -quadraticChar F ((x-1)/(r-1)) := by
  have h : (x⁻¹-1)/(r-1) = (-1)*x⁻¹*((x-1)/(r-1)) := by
    field_simp [hx,sub_ne_zero.mpr hr]; ring
  rw [h,map_mul,map_mul,hm,hs]
  ring

def powModFuel (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, e => if e=0 then 1%m else
      (powModFuel b m f (e/2)^2*b^(e%2))%m

theorem powModFuel_correct (b m f e : ℕ) (h : e<2^f) :
    powModFuel b m f e = b^e%m := by
  induction f generalizing e with
  | zero =>
    have he : e=0 := by simpa using h
    subst e
    rfl
  | succ f ih =>
    by_cases he : e=0
    · subst e
      simp [powModFuel]
    have hf : e/2<2^f := by
      rw [pow_succ] at h
      omega
    rw [powModFuel,ite_eq_right he,ih _ hf]
    calc
      _ = (((b^(e/2)%m)^2%m)*b^(e%2))%m := (Nat.mod_mul_mod ..).symm
      _ = _ := by
        rw [← Nat.pow_mod,Nat.mod_mul_mod,← pow_mul,← pow_add,
          show e/2*2+e%2=e by omega]

def rowBits (p d : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,u =>
    let x := powModFuel (p-2) p 40 u
    let a := ((x+p-1)*(p-3))%p
    let bit := if powModFuel a p 40 ((p-1)/2) == p-1 then 1 else 0
    bit + 2*rowBits p d k (u^2%d)

def seedRows : List (ℕ × ℕ × ℕ) :=
  [(15934555139,7967277569,132),(15934582787,7967291393,240),
   (15934631939,7967315969,234),(15934639619,7967319809,255),
   (15934644227,7967322113,31),(15934684163,7967342081,38),
   (15934791683,7967395841,102),(15934814723,7967407361,47)]

def n : Nat := 19^128

def rowOK (z : ℕ × ℕ × ℕ) : Bool :=
  let (p,d,w) := z
  p==2*d+1 && d%256==1 && n/p^16==2 &&
    powModFuel (p-2) p 40 d==1 && rowBits p d 8 19==w

set_option exponentiation.threshold 600 in
set_option maxRecDepth 30000 in
theorem exact_seed_rows :
    6*2^543≤4*n ∧ 4*n<7*2^543 ∧ seedRows.all rowOK=true := by decide

def pivotCombinations : List Nat := [229,89,243,69,26,138,96,242]

def combine (rows : List Nat) (mask : Nat) : Nat :=
  rows.zipIdx.foldl (fun acc (a,i) => if mask.testBit i then acc ^^^ a else acc) 0

theorem seed_basis_certificate :
    pivotCombinations.map (combine (seedRows.map fun a => a.2.2)) =
       (List.range 8).map (fun j => 2^j) := by decide

theorem first_band_two_seed_11 : ((2:Nat)^11+1)/3=683 := by decide

end Yamamura.Research.DyadicPacketHighRank

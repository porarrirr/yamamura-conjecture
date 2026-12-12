module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.PrimeSquareBlockDual

open Finset Polynomial

/-- An actual odd row at or below the degree must satisfy both shortlist cuts. -/
theorem shortlist_pressure (n p b f W : ℕ) (hW : p ≤ W)
    (hb : b*W≤n) (hf : f<b) (hp : b<p) :
    p*(f+1)≤n ∧ f+2≤p := by
  constructor
  · calc
      p*(f+1) = (f+1)*p := Nat.mul_comm _ _
      _ ≤ b*W := Nat.mul_le_mul (by omega) hW
      _ ≤ n := hb
  · omega

/-- In prime-square degree the upper residue order cannot increase by a
factor q, because the leading polynomial has degree less than q. -/
theorem upper_relative_split (q h F b : ℕ) (hh : 0<h)
    (hb : b≤q) (hF : F<b) (hf : F=h ∨ F=h*q) : F=h := by
  rcases hf with he | he
  · exact he
  · have hg := Nat.mul_le_mul_right q (show 1≤h by omega)
    rw [one_mul,← he] at hg
    omega

/-- A dual form which vanishes on every possible small odd support and
evaluates to 1 certifies a genuinely large odd coordinate. -/
theorem above_of_dual {ι : Type*} (S : Finset ι) (bound : ι → Prop)
    (weight parity : ι → ZMod 2)
    (hsmall : ∀ i∈S, ¬bound i → parity i ≠ 0 → weight i = 0)
    (hdual : ∑ i ∈ S, weight i*parity i = 1) :
    ∃ i ∈ S, bound i ∧ parity i ≠ 0 := by
  by_contra! h
  have hz : ∀ i∈S, weight i*parity i=0 := by
    intro i hi
    by_cases hv : parity i=0
    · simp [hv]
    · have hn : ¬ bound i := fun hb => hv (h i hi hb)
      simp [hsmall i hi hn hv]
  rw [sum_eq_zero hz] at hdual
  exact zero_ne_one hdual

/-- Two dual forms with evaluation matrix the identity prove that no
nonzero linear combination of the packet columns vanishes above the cut. -/
theorem above_independent {ι : Type*} (S : Finset ι) (large : ι → Prop)
    (U V s t : ι → ZMod 2)
    (hs : ∀ i∈S, ¬ large i → U i ≠ 0 ∨ V i ≠ 0 → s i=0)
    (ht : ∀ i∈S, ¬ large i → U i ≠ 0 ∨ V i ≠ 0 → t i=0)
    (h11 : ∑ i ∈ S, s i*U i=1) (h12 : ∑ i ∈ S, s i*V i=0)
    (h21 : ∑ i ∈ S, t i*U i=0) (h22 : ∑ i ∈ S, t i*V i=1)
    (a b : ZMod 2) (hr : ∀ i∈S, large i → a*U i+b*V i=0) :
    a=0 ∧ b=0 := by
  have zero_sum (w : ι → ZMod 2)
      (hw : ∀ i∈S, ¬ large i → U i ≠ 0 ∨ V i ≠ 0 → w i=0) :
      (∑ i ∈ S, w i*(a*U i+b*V i))=0 := by
    apply sum_eq_zero
    intro i hi
    by_cases hl : large i
    · simp [hr i hi hl]
    · by_cases hv : U i ≠ 0 ∨ V i ≠ 0
      · simp [hw i hi hl hv]
      · push Not at hv
        simp [hv.1,hv.2]
  have factoring (w : ι → ZMod 2) :
      (∑ i ∈ S, w i*(a*U i+b*V i)) =
        a*(∑ i ∈ S, w i*U i)+b*(∑ i ∈ S, w i*V i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hS := zero_sum s hs
  have hT := zero_sum t ht
  rw [factoring,h11,h12,mul_one,mul_zero,add_zero] at hS
  rw [factoring,h21,h22,mul_zero,mul_one,zero_add] at hT
  exact ⟨hS,hT⟩

/-- Log-derivative identity used in the independent fast class fold.
It is valid even modulo a prime power if each input specializes to a unit. -/
theorem eval_derivative_prod (R : Type*) [CommRing R] (x : R)
    (a : List R) (g : R → R) (h : ∀ c ∈ a, (x+c)*g c = 1) :
    (derivative ((a.map fun c => X+C c).prod)).eval x =
      ((a.map fun c => X+C c).prod).eval x * (a.map g).sum := by
  induction a with
  | nil => simp
  | cons c a ih =>
    have hc := h c (by simp)
    have ha : ∀ d ∈ a, (x+d)*g d = 1 := fun d hd => h d (by simp [hd])
    simp only [List.map_cons,List.prod_cons,List.sum_cons,derivative_mul,
      derivative_add,derivative_X,derivative_C,add_zero,eval_add,eval_mul,
      one_mul,eval_X,eval_C,ih ha]
    rw [mul_add]
    calc
      _ = ((a.map fun c => X+C c).prod).eval x +
            (x+c)*((a.map fun c => X+C c).prod).eval x*(a.map g).sum := by ring
      _ = _ := by rw [mul_right_comm (x+c) _ (g c),hc,one_mul]

def powModFuel (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, e => if e=0 then 1%m else
      (powModFuel b m f (e/2)^2 * b^(e%2))%m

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
    rw [powModFuel, ite_eq_right he, ih _ hf]
    calc
      _ = (((b^(e/2)%m)^2%m) * b^(e%2))%m := (Nat.mod_mul_mod ..).symm
      _ = _ := by
        rw [← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
          show e/2 * 2 + e%2 = e by omega]

def pm (b e m : ℕ) := powModFuel b m 64 e
def negSymbol (p a : ℕ) : Bool := pm a ((p-1)/2) p == p-1
def zeroSymbol (p a : ℕ) : Bool := a%p == 0
def packetProbe (q p : ℕ) : Bool × Bool × Bool :=
  let a := p-2
  let r := pm a q p
  let s := pm r q p
  let A := (a+p-1)%p
  let R := (r+p-1)%p
  let S := (s+p-1)%p
  ( !(zeroSymbol p A || zeroSymbol p R || zeroSymbol p S),
    Bool.xor (negSymbol p A) (negSymbol p R),
    Bool.xor (negSymbol p R) (negSymbol p S) )

def parityOn (ps : List ℕ) (f : ℕ → Bool) : Bool :=
  ps.foldl (fun a p => Bool.xor a (f p)) false

def checkDual (q : ℕ) (low ps : List ℕ) (u v : Bool) : Bool :=
  !(ps.isEmpty) &&
  (ps.all fun p => (p>3) && (2*p≤q*q) && (q*q<3*p) && (q*q<p*p) &&
    ((p-1)/2<2^64) && (q<2^64) && (packetProbe q p).1) &&
  (low.all fun r => !(parityOn ps (fun p => negSymbol p r))) &&
  (parityOn ps (fun p => (packetProbe q p).2.1) == u) &&
  (parityOn ps (fun p => (packetProbe q p).2.2) == v)

def checkExplicit (q p r R v : ℕ) : Bool :=
  (q*q<p) && ((p-1)%q==0) && ((p-1)%(q*q)!=0) &&
  (r != 1) && (R%p==r) && (pm R q (p*p)==1) && (v%p==0) && (v>0) && (v<p*p)

theorem explicit_modular_checks :
    checkExplicit 227 108961 2860 8865396703 5904487629 = true ∧
    checkExplicit 331 275393 19739 67834548106 42905954007 = true ∧
    checkExplicit 1277 2068741 101957 1519231773832 931618203271 = true ∧
    checkExplicit 1783 3344909 2560500 2933350612231 5997227832278 = true ∧
    checkExplicit 7193 55716979 13054069 518370281821797 1945636460944168 = true ∧
    checkExplicit 7451 58609567 50441 1833888662715081 74005889983931 = true := by decide

def checkDegree (q : ℕ) : Bool :=
  (q % 2 == 1) && (6*2^25≤4*q*q) && (4*q*q<7*2^25)

set_option maxRecDepth 4000
set_option maxHeartbeats 10000000

theorem exact_duals_7103 :
    checkDegree 7103 = true ∧
    checkDual 7103 [14207, 298327] [21022007] true false = true ∧
    checkDual 7103 [14207, 298327] [21022091] false true = true := by decide

theorem exact_duals_7109 :
    checkDegree 7109 = true ∧
    checkDual 7109 [] [21057467, 21057503] true false = true ∧
    checkDual 7109 [] [21057467] false true = true := by decide

theorem exact_duals_7121 :
    checkDegree 7121 = true ∧
    checkDual 7121 [85453] [21128771] true false = true ∧
    checkDual 7121 [85453] [21128719, 21128771] false true = true := by decide

theorem exact_duals_7127 :
    checkDegree 7127 = true ∧
    checkDual 7127 [3477977] [21164239] true false = true ∧
    checkDual 7127 [3477977] [21164239, 21164431] false true = true := by decide

theorem exact_duals_7129 :
    checkDegree 7129 = true ∧
    checkDual 7129 [28517, 1653929] [21176143, 21176159, 21176251, 21176423] true false = true ∧
    checkDual 7129 [28517, 1653929] [21176159, 21176251, 21176423] false true = true := by decide

theorem exact_duals_7151 :
    checkDegree 7151 = true ∧
    checkDual 7151 [] [21307043, 21307123] true false = true ∧
    checkDual 7151 [] [21307123] false true = true := by decide

theorem exact_duals_7159 :
    checkDegree 7159 = true ∧
    checkDual 7159 [] [21354911, 21354943] true false = true ∧
    checkDual 7159 [] [21354911] false true = true := by decide

theorem exact_duals_7177 :
    checkDegree 7177 = true ∧
    checkDual 7177 [43063, 258373] [21462239, 21462319] true false = true ∧
    checkDual 7177 [43063, 258373] [21462239] false true = true := by decide

theorem exact_duals_7187 :
    checkDegree 7187 = true ∧
    checkDual 7187 [] [21522103, 21522139] true false = true ∧
    checkDual 7187 [] [21522103] false true = true := by decide

theorem exact_duals_7193 :
    checkDegree 7193 = true ∧
    checkDual 7193 [14387, 43159, 4891241] [21558151] true false = true ∧
    checkDual 7193 [14387, 43159, 4891241] [21558143, 21558151] false true = true := by decide

theorem exact_duals_7207 :
    checkDegree 7207 = true ∧
    checkDual 7207 [] [21642067, 21642107] true false = true ∧
    checkDual 7207 [] [21642067] false true = true := by decide

theorem exact_duals_7211 :
    checkDegree 7211 = true ∧
    checkDual 7211 [562459] [21666083] true false = true ∧
    checkDual 7211 [562459] [21666059, 21666091] false true = true := by decide

theorem exact_duals_7213 :
    checkDegree 7213 = true ∧
    checkDual 7213 [1413749] [21678071] true false = true ∧
    checkDual 7213 [1413749] [21678071, 21678143, 21678203] false true = true := by decide

theorem exact_duals_7219 :
    checkDegree 7219 = true ∧
    checkDual 7219 [] [21714223, 21714263] true false = true ∧
    checkDual 7219 [] [21714223] false true = true := by decide

theorem exact_duals_7229 :
    checkDegree 7229 = true ∧
    checkDual 7229 [101207, 390367] [21774479] true false = true ∧
    checkDual 7229 [101207, 390367] [21774391, 21774451, 21774479] false true = true := by decide

theorem exact_duals_7237 :
    checkDegree 7237 = true ∧
    checkDual 7237 [2561899] [21822571, 21822643] true false = true ∧
    checkDual 7237 [2561899] [21822571, 21822683] false true = true := by decide

theorem exact_duals_7243 :
    checkDegree 7243 = true ∧
    checkDual 7243 [] [21858799, 21858979] true false = true ∧
    checkDual 7243 [] [21858979] false true = true := by decide

theorem exact_duals_7247 :
    checkDegree 7247 = true ∧
    checkDual 7247 [753689] [21882967, 21883031, 21883039] true false = true ∧
    checkDual 7247 [753689] [21883031] false true = true := by decide

theorem exact_duals_7253 :
    checkDegree 7253 = true ∧
    checkDual 7253 [] [21919223, 21919319] true false = true ∧
    checkDual 7253 [] [21919223] false true = true := by decide

theorem exact_duals_7283 :
    checkDegree 7283 = true ∧
    checkDual 7283 [] [22100899] true false = true ∧
    checkDual 7283 [] [22100887] false true = true := by decide

theorem exact_duals_7297 :
    checkDegree 7297 = true ∧
    checkDual 7297 [] [22185931] true false = true ∧
    checkDual 7297 [] [22186147] false true = true := by decide

theorem exact_duals_7307 :
    checkDegree 7307 = true ∧
    checkDual 7307 [102299] [22246831, 22246843] true false = true ∧
    checkDual 7307 [102299] [22246963] false true = true := by decide

theorem exact_duals_7309 :
    checkDegree 7309 = true ∧
    checkDual 7309 [] [22259123] true false = true ∧
    checkDual 7309 [] [22259207] false true = true := by decide

theorem exact_duals_7321 :
    checkDegree 7321 = true ∧
    checkDual 7321 [9956561] [22332251] true false = true ∧
    checkDual 7321 [9956561] [22332251, 22332371] false true = true := by decide

theorem exact_duals_7331 :
    checkDegree 7331 = true ∧
    checkDual 7331 [131959, 219931] [22393243] true false = true ∧
    checkDual 7331 [131959, 219931] [22393303, 22393367] false true = true := by decide

theorem exact_duals_7333 :
    checkDegree 7333 = true ∧
    checkDual 7333 [] [22405459, 22405567] true false = true ∧
    checkDual 7333 [] [22405459] false true = true := by decide

theorem exact_duals_7349 :
    checkDegree 7349 = true ∧
    checkDual 7349 [] [22503251] true false = true ∧
    checkDual 7349 [] [22503251, 22503527] false true = true := by decide

theorem exact_duals_7351 :
    checkDegree 7351 = true ∧
    checkDual 7351 [] [22515503] true false = true ∧
    checkDual 7351 [] [22515503, 22515511] false true = true := by decide

theorem exact_duals_7369 :
    checkDegree 7369 = true ∧
    checkDual 7369 [] [22625923, 22625947] true false = true ∧
    checkDual 7369 [] [22625947] false true = true := by decide

theorem exact_duals_7393 :
    checkDegree 7393 = true ∧
    checkDual 7393 [29573] [22773539, 22773551] true false = true ∧
    checkDual 7393 [29573] [22773539, 22773551, 22773643] false true = true := by decide

theorem exact_duals_7411 :
    checkDegree 7411 = true ∧
    checkDual 7411 [489127] [22884559, 22884571, 22884623] true false = true ∧
    checkDual 7411 [489127] [22884559, 22884623] false true = true := by decide

theorem exact_duals_7417 :
    checkDegree 7417 = true ∧
    checkDual 7417 [] [22921631, 22921663] true false = true ∧
    checkDual 7417 [] [22921663] false true = true := by decide

theorem exact_duals_7433 :
    checkDegree 7433 = true ∧
    checkDual 7433 [14867] [23020687] true false = true ∧
    checkDual 7433 [14867] [23020643, 23020663, 23020687] false true = true := by decide

theorem exact_duals_7451 :
    checkDegree 7451 = true ∧
    checkDual 7451 [] [23132287] true false = true ∧
    checkDual 7451 [] [23132251] false true = true := by decide

theorem exact_duals_7457 :
    checkDegree 7457 = true ∧
    checkDual 7457 [] [23169539] true false = true ∧
    checkDual 7457 [] [23169539, 23169547] false true = true := by decide

theorem exact_duals_7459 :
    checkDegree 7459 = true ∧
    checkDual 7459 [] [23181959, 23181979] true false = true ∧
    checkDual 7459 [] [23181959] false true = true := by decide

theorem exact_duals_7477 :
    checkDegree 7477 = true ∧
    checkDual 7477 [] [23294023] true false = true ∧
    checkDual 7477 [] [23294023, 23294039] false true = true := by decide

theorem exact_duals_7481 :
    checkDegree 7481 = true ∧
    checkDual 7481 [] [23318903, 23318923] true false = true ∧
    checkDual 7481 [] [23318923] false true = true := by decide

theorem exact_duals_7487 :
    checkDegree 7487 = true ∧
    checkDual 7487 [] [23356331] true false = true ∧
    checkDual 7487 [] [23356331, 23356343] false true = true := by decide

theorem exact_duals_7489 :
    checkDegree 7489 = true ∧
    checkDual 7489 [1123351] [23368831, 23368847, 23368903] true false = true ∧
    checkDual 7489 [1123351] [23368831, 23368903] false true = true := by decide

theorem exact_duals_7499 :
    checkDegree 7499 = true ∧
    checkDual 7499 [104987] [23431267, 23431283, 23431327] true false = true ∧
    checkDual 7499 [104987] [23431267, 23431283] false true = true := by decide

theorem exact_duals_7507 :
    checkDegree 7507 = true ∧
    checkDual 7507 [] [23481299] true false = true ∧
    checkDual 7507 [] [23481299, 23481307] false true = true := by decide

theorem exact_duals_7517 :
    checkDegree 7517 = true ∧
    checkDual 7517 [] [23544011] true false = true ∧
    checkDual 7517 [] [23543899, 23544011] false true = true := by decide

theorem exact_duals_7523 :
    checkDegree 7523 = true ∧
    checkDual 7523 [45139] [23581471, 23581531, 23581559] true false = true ∧
    checkDual 7523 [45139] [23581531] false true = true := by decide

theorem exact_duals_7529 :
    checkDegree 7529 = true ∧
    checkDual 7529 [] [23619107] true false = true ∧
    checkDual 7529 [] [23619143] false true = true := by decide

theorem exact_duals_7537 :
    checkDegree 7537 = true ∧
    checkDual 7537 [] [23669339, 23669407] true false = true ∧
    checkDual 7537 [] [23669339] false true = true := by decide

theorem exact_duals_7541 :
    checkDegree 7541 = true ∧
    checkDual 7541 [6017719] [23694491, 23694511, 23694547] true false = true ∧
    checkDual 7541 [6017719] [23694511] false true = true := by decide

theorem exact_duals_7547 :
    checkDegree 7547 = true ∧
    checkDual 7547 [] [23732183] true false = true ∧
    checkDual 7547 [] [23732299] false true = true := by decide

theorem exact_duals_7549 :
    checkDegree 7549 = true ∧
    checkDual 7549 [] [23744827] true false = true ∧
    checkDual 7549 [] [23744779, 23744827] false true = true := by decide

theorem exact_duals_7559 :
    checkDegree 7559 = true ∧
    checkDual 7559 [] [23807711] true false = true ∧
    checkDual 7559 [] [23807731] false true = true := by decide

theorem exact_duals_7561 :
    checkDegree 7561 = true ∧
    checkDual 7561 [] [23820343, 23820487] true false = true ∧
    checkDual 7561 [] [23820343] false true = true := by decide

theorem exact_duals_7573 :
    checkDegree 7573 = true ∧
    checkDual 7573 [75731] [23895979, 23896007] true false = true ∧
    checkDual 7573 [75731] [23895979, 23896007, 23896027] false true = true := by decide

theorem exact_duals_7577 :
    checkDegree 7577 = true ∧
    checkDual 7577 [] [23921251] true false = true ∧
    checkDual 7577 [] [23921231, 23921251] false true = true := by decide

theorem exact_duals_7583 :
    checkDegree 7583 = true ∧
    checkDual 7583 [2745047] [23959183] true false = true ∧
    checkDual 7583 [2745047] [23959279] false true = true := by decide

theorem exact_duals_7589 :
    checkDegree 7589 = true ∧
    checkDual 7589 [] [23997067] true false = true ∧
    checkDual 7589 [] [23997107] false true = true := by decide

theorem exact_duals_7591 :
    checkDegree 7591 = true ∧
    checkDual 7591 [] [24009803] true false = true ∧
    checkDual 7591 [] [24009743, 24009803] false true = true := by decide

theorem exact_duals_7603 :
    checkDegree 7603 = true ∧
    checkDual 7603 [91237] [24085771] true false = true ∧
    checkDual 7603 [91237] [24085879] false true = true := by decide

theorem exact_duals_7607 :
    checkDegree 7607 = true ∧
    checkDual 7607 [5477041] [24111179] true false = true ∧
    checkDual 7607 [5477041] [24111119, 24111187] false true = true := by decide

theorem exact_duals_7621 :
    checkDegree 7621 = true ∧
    checkDual 7621 [] [24199919] true false = true ∧
    checkDual 7621 [] [24199907, 24199919] false true = true := by decide

theorem exact_duals_7639 :
    checkDegree 7639 = true ∧
    checkDual 7639 [229171] [24314371] true false = true ∧
    checkDual 7639 [229171] [24314327, 24314351, 24314371] false true = true := by decide

theorem exact_duals_7643 :
    checkDegree 7643 = true ∧
    checkDual 7643 [1253453] [24339811, 24339823, 24339851] true false = true ∧
    checkDual 7643 [1253453] [24339851] false true = true := by decide

theorem exact_duals_7649 :
    checkDegree 7649 = true ∧
    checkDual 7649 [] [24378019] true false = true ∧
    checkDual 7649 [] [24378019, 24378071] false true = true := by decide

end Yamamura.PrimeSquareBlockDual

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

public section

namespace Yamamura.PureCubeUniformUpper

/-- Transfer of the two-prime Newton-polygon degree sets, excluding proper
factor degrees. The Newton polygon theorem supplies the two disjunctions. -/
theorem disjoint_proper_degrees (b l m d : ℕ) (hl : b<2*l)
    (hm : b<2*m) (hneq : l≠m) (hlb : l≤b) (hmb : m≤b)
    (hlD : d=l-1 ∨ d=b-l) (hmD : d=m-1 ∨ d=b-m) : False := by
  rcases hlD with x|x <;> rcases hmD with y|y <;> omega

/-- Positive root degree and odd Teichmüller coefficient force all
relative exponents into a finite layer budget. -/
theorem cauchy_budget (Q b L : ℕ)
    (hC : 2*Q+Q^2+1≤2*b) (hB : 2*b<L*Q) : Q+2<L := by
  by_contra! h
  have hh := Nat.mul_le_mul_right Q h
  rw [add_mul,←pow_two] at hh
  omega

/-- Passing to the q residue rows indexed by multiples of Q/q
reduces the digit/row bound to the compressed digit. -/
theorem compressed_digit_bound (b Q q M : ℕ) (hq : 0<q)
    (hB : 2*b<M*Q) : 2*(q*b/Q)<q*M := by
  have hs := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (q*b) Q)
  have ht := Nat.mul_lt_mul_of_pos_left hB hq
  have htotal : (2*(q*b/Q))*Q < (q*M)*Q := by
    calc
      _ = 2*((q*b/Q)*Q) := Nat.mul_assoc _ _ _
      _ ≤ 2*(q*b) := hs
      _ = q*(2*b) := by ac_rfl
      _ < q*(M*Q) := ht
      _ = _ := (Nat.mul_assoc _ _ _).symm
  exact Nat.lt_of_mul_lt_mul_right htotal

/-- The two exponential bounds are incompatible, used to remove the
nonsplit sectors uniformly instead of selecting an exponent progression. -/
theorem exponential_bounds_conflict (q E J i L p : ℕ)
    (hq : 2≤q) (hE : J+i+3*q*L^2≤E)
    (hp : q^(E-J-i)<p) (hheight : p≤2^(3*q*L^2)) : False := by
  have hb : 3*q*L^2≤E-J-i := by omega
  have h₁ : 2^(3*q*L^2)≤q^(3*q*L^2) := Nat.pow_le_pow_left hq _
  have h₂ : q^(3*q*L^2)≤q^(E-J-i) := Nat.pow_le_pow_right (by omega) hb
  exact (not_lt_of_ge (hheight.trans (h₁.trans h₂))) hp

/-- Explicit small-band Bezout certificates with integral coefficients,
valid after reduction in any commutative ring. -/
theorem short_row_bezout {R : Type*} [CommRing R] (x : R) :
    (-2*x+17)*(5*x^2+8*x+20)+(5*x-42)*(2*x^2+3*x+6)=88 := by ring

theorem long_row_bezout {R : Type*} [CommRing R] (x : R) :
    (-93*x^2-814*x+5554)*(40*x^3+55*x^2+88*x+220)+
      (1240*x^2+10905*x-73422)*(3*x^3+4*x^2+6*x+12)=340816 := by ring

theorem long_constant_factors : (340816 : ℕ)=2^4*7*17*179 := by decide

/-- At p=1+4T with T odd the sole leading Band-2 root is nonsquare. -/
theorem split_band_two_nonresidue (p T : ℕ)
    (h : p=1+4*T) (ht : T%2=1) (hp : p.Prime) :
    ¬ IsSquare (-2 : ZMod p) := by
  have h₈ : p%8=5 := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  rw [ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)]
  omega

def powModFuel (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | k+1, e => if e=0 then 1%m else
      ((powModFuel a m k (e/2))^2*a^(e%2))%m

theorem powModFuel_correct (a m f e : ℕ) (h : e<2^f) :
    powModFuel a m f e=a^e%m := by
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
      _ = (((a^(e/2)%m)^2%m)*a^(e%2))%m := (Nat.mod_mul_mod ..).symm
      _ = _ := by
        rw [← Nat.pow_mod,Nat.mod_mul_mod,← pow_mul,← pow_add,
          show e/2*2+e%2=e by omega]

def pm (a e m : ℕ) := powModFuel a m 128 e

def depth_one_data (r j u v : ℕ) : Bool :=
  let p := 86093443
  (u%p == r) && (pm u (3^j) (p*p) == 1) &&
    (pm u (3^(j-1)) (p*p) != 1) && (v%p == 0) && (0<v) && (v<p*p)

set_option maxRecDepth 10000 in
theorem verify_full_collision_residues :
    depth_one_data 50500327 16 7206673817898267 2843274697124350 = true ∧
    depth_one_data 41325464 15 3247783919450884 5792630721442795 = true ∧
    pm 22965465 (3^16) 86093443 != 1 := by decide

/-- Repeated cubing checks huge pure 3-power orders without
constructing the unreduced power. -/
def cubeIter (p a : ℕ) : ℕ → ℕ
  | 0 => a%p
  | j+1 => (cubeIter p a j ^ 3)%p

theorem cubeIter_correct (p a j : ℕ) :
    cubeIter p a j=a^(3^j)%p := by
  induction j with
  | zero => simp [cubeIter]
  | succ j ih => rw [cubeIter,ih,← Nat.pow_mod,← pow_mul,pow_succ]

def strictQ3Prime784 : ℕ := 25695151724092177235786122967440483922379839181093565400304650988212774638775434889094773410596771221533392884802955665459445670352436493332376200803627002208566956384207622106677955573476835798895147076711635426395948706168224550748721967987199040278518923003130379734165333754416352024684434059171968399627048413065822069411749120795050596744147814541717988553251546328819
def strictQ3Root779 : ℕ := 10616369692721473162355608936502544098031734323631038529216368130412557911160890284181720263613410763022194949481081183476185740890247232448503778432846054826282726996382823629391505026291684827288478415213011523073192256525622662847276341264122543285052626820708549088846084931600348992165140609337124053204541699567914165886561674228453204890066605703087156730720580011127
def strictQ3Root782 : ℕ := 12701246820641581963804969087054573200274516366577328825911521780234999376920008070742355642037789625590135416476944093378453142016529809773451574278715306906087162791844097614403784140616603804381991627216329173107864541487317998437658150556145585297929349000312470743347910153133508726656417914063116839593233963576692564212681406205244411297575071352550932158128360620939

def cubicControl (r j : ℕ) : Bool :=
  let p := strictQ3Prime784
  ((3*r^3+4*r^2+6*r+12)%p == 0) &&
    (cubeIter p r j == 1) && (cubeIter p r (j-1) != 1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem strict_q3_784_root_arithmetic :
    cubicControl strictQ3Root779 779 = true ∧
    cubicControl strictQ3Root782 782 = true := by decide

/-- Termwise even part of the finite logarithm, written without
division so that the algebraic step holds over every commutative ring. -/
theorem even_term_pair {R : Type*} [CommRing R] (s a : R) (k : ℕ) :
    a*s^(2*k)+a*(-s)^(2*k)=2*a*(s^2)^k := by
  rw [pow_mul,pow_mul,neg_sq]
  ring

theorem odd_term_pair {R : Type*} [CommRing R] (s a : R) (k : ℕ) :
    a*s^(2*k+1)+a*(-s)^(2*k+1)=0 := by
  rw [pow_succ,pow_succ,pow_mul,pow_mul,neg_sq]
  ring

def finiteLogQuotient (p z : ℕ) : ℕ :=
  let m := p*p
  ((2*m+1-pm z p m-pm ((m+1-z%m)%m) p m)%m)/p

def fastDepthFour (p r R : ℕ) : ℕ :=
  let d := (p-1)/2
  let s := pm r ((d+1)/2) p
  let tail := ([d-3,d-2,d-1,d] : List ℕ).foldl (fun a j => a+pm r j p*pm j (p-2) p) 0
  let half := (finiteLogQuotient p s+finiteLogQuotient p (p-s)+p-tail%p)%p
  let coeff := (1+r+pm r 2 p+pm r 3 p)%p
  let rest := (1+coeff*finiteLogQuotient p r+pm r 4 p*half)%p
  let m := p*p
  let b := ([1,2,3,4] : List ℕ).foldl
    (fun a j => a+pm R (p*j) m*((1+(j-1)*m)/j)) 0
  (p*rest+b)%m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fast_matches_dense_at_18 :
    fastDepthFour 86093443 50500327 7206673817898267=2843274697124350 ∧
    fastDepthFour 86093443 41325464 3247783919450884=5792630721442795 := by decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 1000 in
/-- The canceled split prime is not the only probe of this degree. -/
theorem separate_784_band_two_witness :
    2*113^182 < (3:ℕ)^784 ∧ (3:ℕ)^784 < 3*113^182 ∧
    ((((pm 111 (3^784%112) 113)+112)%113) * pm 110 111 113)%113=71 ∧
    pm 71 56 113=112 := by decide

end Yamamura.PureCubeUniformUpper

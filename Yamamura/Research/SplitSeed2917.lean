module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

public section

open Finset

namespace Yamamura.Research.SplitSeed2917

/-- Hensel representatives $\bmod 2917^2$, indexed by the powers
of the order-81 element $5^{36}$ modulo 2917. -/
def lifts : Array ℕ := #[1,7220339,4574152,7270699,1983666,413522,8382747,3476422,3590395,7105385,5811140,5506335,181734,8297358,3028713,4857034,3456581,499500,7165627,7576387,1200854,6569617,958525,394045,4248547,785748,5625599,1598763,1052140,3305148,3649102,4223745,15764,6524732,2606742,564206,343749,951834,2577538,5071248,6366041,6783233,111986,2688251,5868072,909804,1255553,3300754,7126617,3395675,3442553,3398664,6493320,1754369,6910125,236410,629589,6097977,2301478,8079603,2110299,2425725,4354288,1059755,1745915,425016,3255907,2354379,7205832,3539869,2364057,2141317,433458,8185838,4007281,3321544,4154689,4672291,861678,1229821,1128921]

def harmonicValues : Array ℕ := #[6938411,761222,3239947,6432659,1033733,3246905,6865851,7666323,8422922,4104056,7577217,4287599,6780123,5515119,6892862,1194007,3442324,594440,8012738,2553804,1130144,4787665,1018532,5732721,3773272,3519206,4207354,8429637,5832834,2909407,6358914,2116172,2508763,2966661,952231,3370208,5233459,8255415,2928805,3696679,4773441,7335565,983870,2940341,2764954,4227628,1086428,1179400,5795504,420842,2568783,4629312,5299429,138724,7832422,3966264,7429599,4787605,7436108,2733607,2566148,7188992,5941570,727788,452278,1850410,3902216,7321836,1315021,7050963,3929756,7167761,681599,8279165,3879866,147850,5548161,5490089,1635559,8200358,3458008]

def evalRow (i : ℕ) : ZMod (2917^2) :=
  let w := (lifts[i]! : ZMod (2917^2))
  ∑ j ∈ range 81, w^(j+1)*(((j+1 : ℕ) : ZMod (2917^2))⁻¹)

def rowOK (i : ℕ) : Bool :=
  decide ((lifts[i]! : ZMod (2917^2))^81=1) &&
  decide ((lifts[i]! : ZMod 2917) = (5 : ZMod 2917)^(36*i)) &&
  decide (evalRow i = (harmonicValues[i]! : ZMod (2917^2))) &&
  decide (harmonicValues[i]! % (2917^2) ≠ 0)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem row_certificate_all :
    (List.range 81).all rowOK = true := by decide +kernel

theorem row_certificate (i : ℕ) (hi : i < 81) : rowOK i = true :=
  List.all_eq_true.mp row_certificate_all i (List.mem_range.mpr hi)

theorem prime_2917 : Nat.Prime 2917 := by norm_num

set_option maxRecDepth 8000 in
theorem distinct_residue_roots :
    ((List.range 81).map (fun i => ((lifts[i]! : ℕ) : ZMod 2917))).Nodup := by decide +kernel

set_option maxRecDepth 8000 in
theorem unique_singular_row :
    (List.range 81).filter (fun i => harmonicValues[i]! % 2917 == 0) = [56] := by
  decide +kernel

theorem singular_row_values :
    lifts[56]! = 629589 ∧ lifts[56]! % 2917 = 2434 ∧
    harmonicValues[56]! = 2917*2547 := by decide +kernel

theorem identity_harmonic_unit : harmonicValues[0]! % 2917 = 1785 := by
  decide +kernel

/-- Reduce a nonidentity seed unit after its exact power of 2917
has been removed. The index-zero factor is omitted. -/
def normalizedUnitAt (i : ℕ) : ZMod 2917 :=
  let h := harmonicValues[i]!
  if i=0 then 1 else if 2917 ∣ h then ((h/2917 : ℕ) : ZMod 2917) else (h : ZMod 2917)

set_option maxRecDepth 8000 in
theorem exact_normalized_unit :
    (81 : ZMod 2917)*(∏ i ∈ range 81, normalizedUnitAt i) = 1160 := by
  decide +kernel

theorem normalized_unit_euler :
    (1160 : ZMod 2917)^1458 = -1 := by decide +kernel

end Yamamura.Research.SplitSeed2917

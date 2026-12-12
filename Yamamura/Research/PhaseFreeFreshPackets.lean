import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Yamamura.Research.PhaseFreeFreshPackets

open scoped BigOperators

def geom {K : Type*} [Semiring K] (x : K) (q : ℕ) : K :=
  ∑ j ∈ Finset.range q, x^j

theorem geometric_plus {K : Type*} [Field K] (x : K) (q : ℕ)
    (hp : x^q=x) (hq : (q:K)=1) : geom x q=1 := by
  by_cases h : x=1
  · subst x
    simpa [geom] using hq
  · apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom, geom_sum_mul, hp, one_mul]

theorem geometric_minus {K : Type*} [Field K] (x : K) (q : ℕ)
    (h0 : x≠0) (hp : x^q=x⁻¹) (hq : (q:K) = -1) :
    geom x q= -x⁻¹ := by
  by_cases h : x=1
  · subst x
    simpa [geom] using hq
  · apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom,geom_sum_mul,hp]
    field_simp;
    ring

private def trace (v : List (ZMod 8)) : ZMod 8 := v.sum
private def trace₂ (v : List (ZMod 8)) : ZMod 8 := (v.map (fun x => x^2)).sum

/-- Integral parity of the trace-square minus the trace of squares. -/
theorem trace_even_identity (v : List (ZMod 8)) :
    4*(trace v^2-trace₂ v)=0 := by
  induction v with
  | nil => simp [trace,trace₂]
  | cons a v ih =>
    simp only [trace,trace₂,List.map_cons,List.sum_cons] at *
    calc
      4*((a+v.sum)^2-(a^2+(v.map (fun x : ZMod 8 => x^2)).sum)) =
          4*(v.sum^2-(v.map (fun x : ZMod 8 => x^2)).sum)+8*a*v.sum := by ring
      _ = 0 := by
        have e : (8 : ZMod 8)=0 := by decide
        simp only [ih,e,zero_mul,zero_add]

/-- Two trace moments recover a complete dyadic norm modulo eight;
there is no division by two in the statement. -/
theorem dyadic_two_traces (v : List (ZMod 8)) :
    (v.map (fun x => 1+2*x)).prod =
      1+2*trace v+2*(trace v^2-trace₂ v) := by
  induction v with
  | nil => simp [trace,trace₂]
  | cons a v ih =>
    change (1+2*a)*(v.map (fun x => 1+2*x)).prod =
      1+2*(a+trace v)+2*((a+trace v)^2-(a^2+trace₂ v))
    rw [ih]
    calc
      _ = 1+2*(a+trace v)+2*((a+trace v)^2-(a^2+trace₂ v))+
        a*(4*(trace v^2-trace₂ v)) := by ring
      _ = _ := by rw [trace_even_identity]; simp

theorem dyadic_odd_units_square :
    ∀ z : ZMod 8, z.val%2=1 → z*z=1 := by decide


end Yamamura.Research.PhaseFreeFreshPackets

import Mathlib

/-! Algebraic input for the critical precision gain.
The exact quadratic Taylor correction with witness is the divided geometric
derivative precision core. Higher-order corrections, coefficient valuations,
and the étale quotient bridge remain mathematical obligations. -/

namespace Yamamura.Research.CriticalPrecisionGain

open Polynomial

/-- Exact quadratic Taylor correction: the evaluation error at `a + h` beyond
first order is exactly divisible by `h²`, with explicit witness. This is the
kernel of the second-order precision gain at critical roots. -/
theorem quadratic_correction {R : Type*} [CommRing R] (f : R[X]) (a h : R) :
    ∃ g : R, f.eval (a + h) = f.eval a + f.derivative.eval a * h + h ^ 2 * g := by
  classical
  refine ⟨(divX (divX (taylor a f))).eval h, ?_⟩
  have hP : taylor a f =
      X ^ 2 * divX (divX (taylor a f)) + C ((taylor a f).coeff 1) * X +
        C ((taylor a f).coeff 0) := by
    have h1 : X * divX (taylor a f) + C ((taylor a f).coeff 0) = taylor a f :=
      X_mul_divX_add (taylor a f)
    have h2 : X * divX (divX (taylor a f)) + C ((divX (taylor a f)).coeff 0) =
        divX (taylor a f) := X_mul_divX_add (divX (taylor a f))
    have hc : (divX (taylor a f)).coeff 0 = (taylor a f).coeff 1 := coeff_divX
    calc
      taylor a f = X * divX (taylor a f) + C ((taylor a f).coeff 0) := h1.symm
      _ = X * (X * divX (divX (taylor a f)) + C ((divX (taylor a f)).coeff 0)) +
            C ((taylor a f).coeff 0) := by rw [h2]
      _ = X ^ 2 * divX (divX (taylor a f)) + C ((taylor a f).coeff 1) * X +
            C ((taylor a f).coeff 0) := by
        rw [hc]
        ring
  have hev : (taylor a f).eval h = f.eval (h + a) := by
    rw [taylor_apply, eval_comp]
    simp
  have h0 : (taylor a f).coeff 0 = f.eval a := taylor_coeff_zero a f
  have h1c : (taylor a f).coeff 1 = f.derivative.eval a := taylor_coeff_one a f
  have heval := congrArg (fun Q => Q.eval h) hP
  rw [hev] at heval
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at heval
  rw [h0, h1c] at heval
  rw [add_comm h a] at heval
  linear_combination heval

end Yamamura.Research.CriticalPrecisionGain

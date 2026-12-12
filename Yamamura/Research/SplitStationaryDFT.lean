module

public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.SplitStationaryDFT

theorem rectangular_twiddle {R : Type*} [CommSemiring R]
    (q a b c d : R) :
    (a+q*b)*(c+q*d) = a*c+q*(a*d+b*c)+q^2*(b*d) := by ring

theorem chirp_exponent {R : Type*} [CommRing R]
    (i j h : R) (hh : h+h=1) :
    h*i^2+h*j^2-h*(i-j)^2=i*j := by
  calc
    _ = (h+h)*(i*j) := by ring
    _ = i*j := by rw [hh, one_mul]

end Yamamura.Research.SplitStationaryDFT

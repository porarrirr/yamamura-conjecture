module

public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Yamamura.Research.GrowingSplitWindowBarrier

theorem cover_plus {q k r : ℕ} (h : q ≡ 1 [MOD r]) (hr : r∣k+1) :
    r∣k*q^2+1 := by
  have h' : k*q^2+1 ≡ k+1 [MOD r] := by
    simpa using ((h.pow 2).mul_left k).add_right 1
  exact (h'.dvd_iff (dvd_refl r)).2 hr

theorem cover_minus {q k r : ℕ} (h : q ≡ 1 [MOD r])
    (hq : 0 < q) (hk : 0 < k) (hr : r∣k-1) :
    r∣k*q^2-1 := by
  have hqk : 1≤k*q^2 := Nat.mul_pos hk (Nat.pow_pos hq)
  have h' : (k*q^2-1)+1 ≡ (k-1)+1 [MOD r] := by
    rw [Nat.sub_add_cancel hqk, Nat.sub_add_cancel hk]
    simpa using (h.pow 2).mul_left k
  exact ((Nat.ModEq.add_right_cancel' 1 h').dvd_iff (dvd_refl r)).2 hr

end Yamamura.Research.GrowingSplitWindowBarrier

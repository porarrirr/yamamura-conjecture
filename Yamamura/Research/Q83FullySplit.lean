import Mathlib.Data.Fin.Basic

namespace Yamamura.Research.Q83FullySplit

/-- The finite order cut at conductor 83 after the even sector and the
odd order-41 sector have both been excluded. -/
theorem only_identity :
    ∀ f : Fin 83, f.val ≠ 0 → 82 % f.val = 0 →
      f.val % 2 = 1 → f.val ≠ 41 → f.val = 1 := by
  decide

end Yamamura.Research.Q83FullySplit

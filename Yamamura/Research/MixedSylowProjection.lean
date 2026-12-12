import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Yamamura.Research.MixedSylowProjection

def fold119 (w : ℕ → ZMod 2) (k : ℕ) :=
  ∑ i ∈ Finset.range 8, w (k + 119*i)

def project (w : ℕ → ZMod 2) (k : ℕ) :=
  fold119 w k + fold119 w (k+136) + fold119 w (k+56) +
    fold119 w (k+136+56)

theorem foldShift (w : ℕ → ZMod 2) (s : ℕ)
    (h : ∀ k, w (k+s) = w k) (k : ℕ) :
    fold119 w (k+s) = fold119 w k := by
  unfold fold119
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_right_comm k s (119*i), h]

theorem killEven (w : ℕ → ZMod 2) (h : ∀ k, w (k+476)=w k) :
    ∀ k, fold119 w k = 0 := by
  intro k
  simp [fold119, Finset.sum_range_succ, h]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

theorem killTwo (w : ℕ → ZMod 2) (h : ∀ k, w (k+476)=w k) :
    ∀ k, project w k = 0 := by
  intro k
  simp [project, killEven w h]

theorem killSeven (w : ℕ → ZMod 2) (h : ∀ k, w (k+136)=w k) :
    ∀ k, project w k = 0 := by
  intro k
  have h1 : fold119 w (k+136+56)=fold119 w (k+56) := by
    rw [Nat.add_right_comm k 136 56, foldShift w 136 h]
  rw [project, foldShift w 136 h k, h1]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

theorem killSeventeen (w : ℕ → ZMod 2) (h : ∀ k, w (k+56)=w k) :
    ∀ k, project w k = 0 := by
  intro k
  rw [project, foldShift w 56 h k, foldShift w 56 h (k+136)]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

theorem projection_add (w v : ℕ → ZMod 2) (k : ℕ) :
    project (fun i => w i+v i) k = project w k+project v k := by
  simp [project, fold119, Finset.sum_add_distrib]
  ring

def foldTwo (m : ℕ) (w : ℕ → ZMod 2) (k : ℕ) :=
  w k + w (k+m)

def diff (s : ℕ) (w : ℕ → ZMod 2) (k : ℕ) :=
  w k + w (k+s)

theorem foldTwo_kill (m : ℕ) (w : ℕ → ZMod 2)
    (h : ∀ k, w (k+m)=w k) : ∀ k, foldTwo m w k=0 := by
  intro k
  simp [foldTwo, h]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

theorem foldTwo_period (m s : ℕ) (w : ℕ → ZMod 2)
    (h : ∀ k, w (k+s)=w k) :
    ∀ k, foldTwo m w (k+s)=foldTwo m w k := by
  intro k
  simp [foldTwo, Nat.add_right_comm k s m, h]

theorem diff_period (r s : ℕ) (w : ℕ → ZMod 2)
    (h : ∀ k, w (k+s)=w k) :
    ∀ k, diff r w (k+s)=diff r w k := by
  intro k
  simp [diff, Nat.add_right_comm k s r, h]

theorem diff_kill (s : ℕ) (w : ℕ → ZMod 2)
    (h : ∀ k, w (k+s)=w k) : ∀ k, diff s w k=0 := by
  intro k
  simp [diff, h]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

/-- The same mixed projection for the order-78 conductor. -/
def project39 (w : ℕ → ZMod 2) :=
  diff 6 (diff 26 (foldTwo 39 w))

theorem project39_kills (w : ℕ → ZMod 2)
    (h : (∀ k, w (k+39)=w k) ∨
         (∀ k, w (k+26)=w k) ∨
         (∀ k, w (k+6)=w k)) :
    ∀ k, project39 w k=0 := by
  rcases h with h | h | h
  · intro k
    simp [project39, diff, foldTwo_kill 39 w h]
  · intro k
    change diff 26 (foldTwo 39 w) k + diff 26 (foldTwo 39 w) (k+6) = 0
    have h₀ := diff_kill 26 _ (foldTwo_period 39 26 w h)
    simp [h₀]
  · exact diff_kill 6 _ (diff_period 26 6 _ (foldTwo_period 39 6 w h))

end Yamamura.Research.MixedSylowProjection

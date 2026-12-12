module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Basic

@[expose] public section

namespace Yamamura.Research.SplitCharacterNoGo

/-- A quadratic group character kills each element of odd order. -/
theorem odd_kernel {G K : Type*} [Group G] [Group K] (f : G →* K)
    (x : G) (n : ℕ) (hn : ∃ k, n=2*k+1) (hx : x ^ n = 1)
    (hf : (f x)^2=1) : f x = 1 := by
  obtain ⟨k,hk⟩ := hn
  have hg : (f x)^n=1 := by rw [← map_pow, hx, map_one]
  rw [hk, pow_add, pow_mul, hf, one_pow, one_mul, pow_one] at hg
  exact hg

/-- Kernel neutrality gives a constant character on each congruence fibre. -/
theorem constant_fibre {G U K : Type*} [Group G] [Group U] [Group K]
    (proj : G →* U) (f : G →* K)
    (h : ∀ x : G, proj x=1 → f x=1) {x y : G} (hxy : proj x=proj y) :
    f x=f y := by
  have ht := h (x/y) (by rw [map_div, hxy]; simp)
  rw [map_div, div_eq_one] at ht
  exact ht

/-- A residue-degree multiple gives a neutral contribution to a norm. -/
theorem degree_multiple_neutral {G : Type*} [Monoid G] {x : G}
    {f v : ℕ} (h : x^f=1) (hv : f ∣ v) : x^v=1 := by
  obtain ⟨k,hk⟩ := hv
  rw [hk, pow_mul, h, one_pow]

end Yamamura.Research.SplitCharacterNoGo

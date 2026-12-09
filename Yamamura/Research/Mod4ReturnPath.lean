module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.Mod4ReturnPath

open scoped Finset

/-- The degree-sum formula in a finite simple graph. -/
public theorem sum_degrees_eq_twice_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, G.degree v = 2 * #G.edgeFinset :=
  G.sum_degrees_eq_twice_card_edges

/-- Handshaking parity: the number of odd-degree vertices is even.  This is the graph
parity input for a forced even return path after edge deletion. -/
public theorem even_card_odd_degree_vertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even #{v | Odd (G.degree v)} :=
  G.even_card_odd_degree_vertices

/-- The mod-4 sign carried by a `3 mod 4` edge is self-inverse. -/
public theorem neg_one_sq_zmod_four : (-1 : ZMod 4) ^ 2 = 1 := by
  decide

end Yamamura.Research.Mod4ReturnPath

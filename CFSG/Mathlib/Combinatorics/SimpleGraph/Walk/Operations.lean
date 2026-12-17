module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.SimpleGraph.Walk.Operations`

Lemmas about notions from `Mathlib.Combinatorics.SimpleGraph.Walk.Operations` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem length_append_edge {u v w : V} (δ : G.Walk u v) (h : G.Adj v w) :
    (δ.append (.cons h .nil)).length = δ.length + 1 :=
  Walk.length_append δ _

end

end CFSG

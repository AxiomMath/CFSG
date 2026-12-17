module

public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Simproc
public import Init.Data.Order.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.SimpleGraph.Metric`

Lemmas about notions from `Mathlib.Combinatorics.SimpleGraph.Metric` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideJ55_dist_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  have key : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V),
      H.dist (e u) (e v) ≤ G.dist u v := by
    intro V W G H e u v
    by_cases hr : G.Reachable u v
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      calc H.dist (e u) (e v) ≤ (p.map e.toHom).length := SimpleGraph.dist_le _
        _ = G.dist u v := by rw [SimpleGraph.Walk.length_map, hp]
    · rw [SimpleGraph.dist_eq_zero_of_not_reachable hr]
      have : ¬ H.Reachable (e u) (e v) := fun h => hr (by simpa using h.map e.symm.toHom)
      rw [SimpleGraph.dist_eq_zero_of_not_reachable this]
  refine le_antisymm (key e u v) ?_
  have := key e.symm (e u) (e v)
  simp

theorem exists_adj_adj_of_dist_two {V : Type*} {G : SimpleGraph V} {u w : V}
    (hr : G.Reachable u w) (h : G.dist u w = 2) : ∃ c, G.Adj u c ∧ G.Adj c w := by
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  rw [h] at hq
  cases q with
  | nil => simp at hq
  | @cons _ c _ hac q =>
    cases q with
    | nil => simp at hq
    | @cons _ d _ hcd q =>
      cases q with
      | nil => exact ⟨c, hac, hcd⟩
      | cons _ q => simp at hq

section

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem dist_adj_cases {x y : V} (h : G.Adj x y) (b : V) :
    G.dist x b = G.dist y b ∨ G.dist x b = G.dist y b + 1 ∨ G.dist y b = G.dist x b + 1 := by
  have := h.diff_dist_adj (u := b)
  rw [dist_comm (u := b) (v := x), dist_comm (u := b) (v := y)] at this
  omega

end

end CFSG

end

namespace CFSG.Monster.GMS
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

public theorem length_eq_dist_of_cons {x c y : V} (h : G.Adj x c) (p : G.Walk c y)
    (hp : (Walk.cons h p).length = G.dist x y) : p.length = G.dist c y := by
  have h₁ := dist_le p
  have h₂ := dist_adj_cases h y
  rw [Walk.length_cons] at hp
  omega

end CFSG.Monster.GMS

module

public import Init.Core
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Basic
public import Init.Data.Prod
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.SimpleGraph.Paths`

Lemmas about notions from `Mathlib.Combinatorics.SimpleGraph.Paths` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_isCycle_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) (hac : a ≠ c)
    (hbd : b ≠ d) : ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 4 := by
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
  simp [hab.ne, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hda.ne.symm, hac, hac.symm, hbd]

theorem exists_isCycle_three {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 3 := by
  refine ⟨.cons hab (.cons hbc (.cons hca .nil)), ?_, rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
  simp [hab.ne, hab.ne.symm, hbc.ne, hca.ne, hca.ne.symm]

section

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem isCycle_cons_of_isPath {u w : V} (h : G.Adj u w) (t : G.Walk w u)
    (ht : t.IsPath) (hlen : 2 ≤ t.length) : (Walk.cons h t).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨ht, ?_⟩
  cases t with
  | nil => simp at hlen
  | @cons _ x _ h' t' =>
    rw [Walk.cons_isPath_iff] at ht
    obtain ⟨ht', hw⟩ := ht
    have hxu : x ≠ u := by
      cases t' with
      | nil => simp at hlen
      | cons h'' t'' =>
        rw [Walk.cons_isPath_iff] at ht'
        exact fun hxu => ht'.2 (hxu ▸ t''.end_mem_support)
    rw [Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨fun he => ?_, fun he => hw (t'.snd_mem_support_of_mem_edges he)⟩
    rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact h.ne h₁
    · exact hxu h₁.symm

end

end CFSG

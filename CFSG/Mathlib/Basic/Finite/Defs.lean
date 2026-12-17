module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.Pairwise
public import Init.Data.List.Sort.Basic
public import Init.Data.List.Sort.Lemmas
public import Init.SimpLemmas
public import Mathlib.Data.Set.Finite.Basic

/-!
# Supplementary lemmas for `Mathlib.Basic.Finite.Defs`

Lemmas about notions from `Mathlib.Basic.Finite.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {X : Type*} [Group X] [Finite X]

omit [Group X] in
theorem surj_of_mapsTo {T : Set X} (f : X → X) (hf : Function.Injective f)
    (hm : ∀ y ∈ T, f y ∈ T) : ∀ y ∈ T, ∃ z ∈ T, f z = y := by
  intro y hy
  let F : T → T := fun z => ⟨f z, hm z z.2⟩
  have hF : Function.Injective F := fun a b e => Subtype.ext (hf (congrArg Subtype.val e))
  obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 hF) ⟨y, hy⟩
  exact ⟨z, z.2, congrArg Subtype.val hz⟩

end

section

theorem exists_nodup_sorted {V : Type*} {S : Set V} (hS : S.Finite) (f : V → ℤ) :
    ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧ L.Pairwise (fun a b => f a ≤ f b) := by
  classical
  refine ⟨hS.toFinset.toList.mergeSort (fun a b => decide (f a ≤ f b)),
    List.nodup_mergeSort.2 (Finset.nodup_toList _), fun v => by simp, ?_⟩
  refine (List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp
    (fun h => by simpa using h)
  · simp only [decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _

end

end CFSG

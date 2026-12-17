module

public import Init.Core
public import Mathlib.Data.Fintype.Sets

/-!
# Supplementary lemmas for `Mathlib.Data.Fintype.Sets`

Lemmas about notions from `Mathlib.Data.Fintype.Sets` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ggK1Dp_univ_subtype_map {α β : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (g : α → β) :
    (Finset.univ : Finset {x : α // p x}).val.map (fun x => g x.1) =
      (Finset.univ.filter p).val.map g := by
  rw [← Finset.subtype_univ p]
  rw [show (fun x : {x // p x} => g x.1) = g ∘ (Function.Embedding.subtype p) from rfl]
  rw [← Multiset.map_map]
  congr 1
  rw [← Finset.map_val, Finset.subtype_map]

end CFSG

module

public import Init.Core
public import Init.Data.Option.Basic
public import Mathlib.GroupTheory.Perm.Option

/-!
# Supplementary lemmas for `Mathlib.Logic.Equiv.Option`

Lemmas about notions from `Mathlib.Logic.Equiv.Option` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem lw_comp_symm_map {Λ Λ' : Type} (e : Λ ≃ Λ') (b : Option Λ) :
    (Equiv.optionCongr e).symm (Option.map e b) = b := by
  rw [← Equiv.optionCongr_apply]
  exact Equiv.symm_apply_apply (Equiv.optionCongr e) b

lemma optionCongr_removeNone_of_fixed {α : Type*} [DecidableEq α]
    {σ : Equiv.Perm (Option α)} (h : σ none = none) :
    Equiv.optionCongr (Equiv.removeNone σ) = σ := by
  rw [map_equiv_removeNone, h, Equiv.swap_self]
  exact Equiv.trans_refl σ

end CFSG

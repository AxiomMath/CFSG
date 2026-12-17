module

public import Mathlib.GroupTheory.Perm.List
public import Init.Core
public import Init.Data.List.Basic
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.List`

Lemmas about notions from `Mathlib.GroupTheory.Perm.List` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ssTw_formPerm_three {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    List.formPerm [a, b, c] a = b ∧ List.formPerm [a, b, c] b = c ∧
      List.formPerm [a, b, c] c = a := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [List.formPerm_cons_cons, Equiv.swap_apply_def, hab, hac, hbc.symm,
      hac.symm]

section

theorem permCongr_formPerm
    {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (l : List α) :
    e.permCongr (List.formPerm l) = List.formPerm (l.map e) := by
  induction l with
  | nil =>
      exact e.permCongrHom.map_one
  | cons x l ih =>
      cases l with
      | nil =>
          exact e.permCongrHom.map_one
      | cons y l =>
          simp only [List.formPerm_cons_cons, List.map_cons, e.permCongr_mul, ih]
          congr 1
          ext z
          simp only [Equiv.permCongr_apply, Equiv.swap_apply_def]
          split_ifs <;>
            have hz := e.apply_symm_apply z <;>
            simp_all

end

end CFSG

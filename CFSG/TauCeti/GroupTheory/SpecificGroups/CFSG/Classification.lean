module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Supplementary lemmas for `TauCeti.GroupTheory.SpecificGroups.CFSG.Classification`

Lemmas about notions from `TauCeti.GroupTheory.SpecificGroups.CFSG.Classification` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_alternating_of_iso {S : Type} [Group S] {n : ℕ} (hn : 5 ≤ n)
    (e : S ≃* (TauCeti.CFSGIndex.alternating n hn).Group) : Nat.card S = n.factorial / 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  rw [Nat.card_congr e.toEquiv]
  show Nat.card (alternatingGroup (Fin n)) = _
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]

end CFSG

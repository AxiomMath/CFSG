module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

namespace CFSG.Quasithin.C124.YL.H6
open Subgroup
variable {Γ : Type*} [Group Γ]

public theorem commutator_eq_self_of_equiv_alt_five {Y : Subgroup Γ}
    (e : ↥Y ≃* alternatingGroup (Fin 5)) : ⁅Y, Y⁆ = Y := by
  rw [commutator_eq_map]
  have h5 : 5 ≤ Nat.card (Fin 5) := by simp
  have h : commutator ↥Y = ⊤ := by
    have h1 := commutator_alternatingGroup_eq_top h5
    have h2 : (commutator (alternatingGroup (Fin 5))).map e.symm.toMonoidHom = commutator ↥Y := by
      rw [_root_.commutator, _root_.commutator, Subgroup.map_commutator, Subgroup.map_top,
        MonoidHom.range_eq_top_of_surjective _ e.symm.surjective]
    rw [← h2, h1, Subgroup.map_top, MonoidHom.range_eq_top_of_surjective _ e.symm.surjective]
  rw [h, Subgroup.map_top, Subgroup.range_subtype]

end CFSG.Quasithin.C124.YL.H6

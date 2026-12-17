module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.ZGroup

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.ResA7

public theorem not_isSolvable_alternatingGroup_of_card {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Fintype.card α) : ¬ Group.IsSolvable (alternatingGroup α) := by
  intro h
  refine Equiv.Perm.not_isSolvable α ?_ (Group.isSolvable_of_ker_le_range
    (alternatingGroup α).subtype (Equiv.Perm.sign (α := α)) fun σ hσ => ⟨⟨σ, hσ⟩, rfl⟩)
  rw [Cardinal.mk_fintype]
  exact_mod_cast h5

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.ResA7

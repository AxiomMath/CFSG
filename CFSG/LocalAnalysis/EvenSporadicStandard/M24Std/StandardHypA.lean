module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.Input
public import CFSG.Assembly.LowTwoRankDefs
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.EvenSporadicStandard.M24Std

open Subgroup CFSG.Open CFSG.Blueprint.NativeSporadic
open scoped MatrixGroups

theorem isSimpleGroup_and_not_comm_of_mulEquiv_alt8 {H : Type*} [Group H]
    (e : H ≃* alternatingGroup (Fin 8)) : IsSimpleGroup H ∧ ∃ a b : H, a * b ≠ b * a := by
  have : IsSimpleGroup (alternatingGroup (Fin 8)) := alternatingGroup.isSimpleGroup (by simp)
  refine ⟨e.isSimpleGroup, ?_⟩
  obtain ⟨a, b, hab⟩ := alt8_nonabelian
  exact ⟨e.symm a, e.symm b, fun h => hab (by simpa using congrArg e h)⟩

end CFSG.EvenSporadicStandard.M24Std

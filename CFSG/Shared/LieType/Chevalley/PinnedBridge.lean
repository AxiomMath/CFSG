module

public import CFSG.Blueprint.ChevalleyPinned
public import CFSG.LieType.Chevalley.RootOps.All
public import CFSG.LieType.Steinberg.Adjoint.Group
import CFSG.LieType.Chevalley.PinnedBridge

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint
set_option linter.unusedSectionVars false
variable {L : Type} [Field L]

public theorem coe_xPar_mem_rootSubgroup_G2 {γ : Fin Tag.G2.rank → ℤ} (hγ : IsRoot Tag.G2 γ) (x : L) :
    ((xPar (rootOperatorFamily Tag.G2) γ x : adjointGroup Tag.G2 L) : ModGL Tag.G2 L) ∈
      rootSubgroup Tag.G2 L γ := by
  have h := (rootOperatorFamily Tag.G2).pinnedX_eq_eltUnit L hγ
    (((rootOperatorFamily Tag.G2).pinnedFamilySign γ : L) * x)
  rw [← mul_assoc, (rootOperatorFamily Tag.G2).pinnedFamilySign_mul_self L, one_mul] at h
  rw [xPar_of_isRoot hγ, RootOperatorFamily.coe_eltElement, ← h]
  exact Subgroup.subset_closure ⟨_, rfl⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

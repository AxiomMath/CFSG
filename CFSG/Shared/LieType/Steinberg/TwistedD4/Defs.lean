module

public import CFSG.Blueprint.ChevalleyPinned
public import CFSG.LieType.Steinberg.TwistedD4.Defs
import CFSG.LieType.Chevalley.PinnedBridge

namespace CFSG.RankThree.PartOne.D4RC
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open CFSG.LieType.Steinberg.TwistedD4
variable {K : Type} [Field K]

public theorem rg_coe_xPar_mem {γ : Fin d4.rank → ℤ} (hγ : IsRoot d4 γ) (c : K) :
    ((xPar (rootOperatorFamily d4) γ c : adjointGroup d4 K) : ModGL d4 K) ∈
      rootSubgroup d4 K γ := by
  have h := (rootOperatorFamily d4).pinnedX_eq_eltUnit K hγ
    (((rootOperatorFamily d4).pinnedFamilySign γ : K) * c)
  rw [← mul_assoc, (rootOperatorFamily d4).pinnedFamilySign_mul_self K γ, one_mul] at h
  rw [xPar_of_isRoot hγ]
  exact mem_rootSubgroup.2 ⟨_, h⟩

end CFSG.RankThree.PartOne.D4RC

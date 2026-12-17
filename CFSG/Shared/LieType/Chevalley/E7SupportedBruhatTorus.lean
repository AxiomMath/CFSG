module

public import CFSG.LieType.Chevalley.E7SupportedBruhatTorus
import CFSG.LieType.Chevalley.GraphFixedCompatibleDiagonal

namespace CFSG.ComponentClassification.CatLeafProof
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem torusRootChar_rootDiagUnit
    (l : Fin τ.rank → Kˣ) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    torusRootChar (rootDiagUnit τ l) α = ((rootChar l α : Kˣ) : K) :=
  torusRootChar_eq_of_apply hα (rootDiag_rootVec l hα)

end CFSG.ComponentClassification.CatLeafProof

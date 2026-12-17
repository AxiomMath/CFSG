module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoPglFaithful

namespace CFSG.RankThree.PartTwo.Sec8.Hering611
open CFSG.GorensteinWalter
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo

public theorem conj_injective_psl2 (K : Type) [Field K] [Finite K] :
    Function.Injective (MulAut.conj : PSL2 K →* MulAut (PSL2 K)) := by
  intro x y hxy
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  apply CFSG.ComponentClassification.CatalogueSchreierLinearTwo.pglAction_injective K
  rw [CFSG.ComponentClassification.CatalogueSchreierLinearTwo.pglAction_toPGL,
    CFSG.ComponentClassification.CatalogueSchreierLinearTwo.pglAction_toPGL]
  exact hxy

end CFSG.RankThree.PartTwo.Sec8.Hering611

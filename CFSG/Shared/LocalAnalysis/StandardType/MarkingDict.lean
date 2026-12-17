module

public import CFSG.LocalAnalysis.StandardType.MarkingDict
public import CFSG.Open.GLADefs

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG
open CFSG.Open
open CFSG.Blueprint
open scoped MatrixGroups Pointwise

public theorem lieModel_of_markedModel_twE6 {X : Type} [Group X] {lab : GLALabel}
    (htag : lab.tag = .twE6) (h : CFSG.StandardType.MarkedModel lab X) :
    CFSG.Blueprint.LieModel X .twistedE6 0 2 lab.n := by
  obtain ⟨t, l, n⟩ := lab
  simp only at htag
  subst htag
  simpa [CFSG.StandardType.MarkedModel, CFSG.StandardType.markTag,
    CFSG.StandardType.markRank, CFSG.StandardType.markChar,
    CFSG.StandardType.markDeg] using h

end CFSG.LocalAnalysis.GLTheoremA

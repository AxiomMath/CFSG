module

public import CFSG.Blueprint.Catalog
public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourActionData
import CFSG.LocalAnalysis.ComponentClassification.PSL3FourExactModel

namespace CFSG.EvenSporadicStandard.L34Q8
open CFSG.ComponentClassification.PSL3Four
open Subgroup

public theorem nonempty_equiv_S_of_lieModel {X : Type} [Group X]
    (h : CFSG.Blueprint.LieModel X .PSL 3 2 2) : Nonempty (X ≃* ↥S) :=
  nonempty_equiv_of_stated X
    (Blueprint.LieModel.statedClassicalModel h (by decide))

end CFSG.EvenSporadicStandard.L34Q8

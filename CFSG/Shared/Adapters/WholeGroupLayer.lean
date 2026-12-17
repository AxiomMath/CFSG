module

public import CFSG.LocalAnalysis.ComponentClassification.GeneralizedFitting
import CFSG.Adapters.WholeGroupLayer

namespace CFSG.ComponentClassification.GSLit

public theorem generalizedFitting_eq_top_of_simple {X : Type*} [Group X] [Finite X] [IsSimpleGroup X] :
    GeneralizedFitting.subgroup X = ⊤ :=
  (CFSG.generalizedFitting_eq_componentClassification X).symm.trans
    (CFSG.Adapters.generalizedFitting_eq_top_of_isSimpleGroup X)

end CFSG.ComponentClassification.GSLit

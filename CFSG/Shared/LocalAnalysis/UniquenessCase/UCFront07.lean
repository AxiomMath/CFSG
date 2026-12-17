module

public import CFSG.LocalAnalysis.UniquenessCase.UC22S20
public import CFSG.LocalAnalysis.UniquenessCase.UCFront07

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem hinf_eq_derInf (H : Subgroup G) : Hinf H = F07.DerInf H := rfl

end CFSG.LocalAnalysis.UniquenessCase.UC22

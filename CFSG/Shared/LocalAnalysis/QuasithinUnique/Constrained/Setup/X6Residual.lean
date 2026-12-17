module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X6Residual
public import CFSG.Quasithin.Background.A3ComponentsBasic

namespace CFSG.QuasithinUnique.A5.Kc3G2
open CFSG.QuasithinUnique
open CFSG.QuasithinUnique.Setup.X6
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem dInf_eq_perfectCore' (M : Subgroup G) : dInf M = perfectCore M :=
  le_antisymm
    (le_perfectCore_of_perfect (dInf_le M) (Subgroup.isPerfect_iff.mp (dInf_isPerfect M)))
    (le_dInf_of_perfect (Subgroup.isPerfect_iff.mpr (perfectCore_perfect M)) (perfectCore_le M))

end CFSG.QuasithinUnique.A5.Kc3G2

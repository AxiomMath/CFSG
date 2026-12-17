module

public import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.Blocks
import CFSG.LocalAnalysis.QuasithinUnique.GammaFamiliesBasic

namespace CFSG.QuasithinUnique.A5
open CFSG.Open
variable {G : Type*} [Group G]

public theorem blockU_map_equiv (f : G ≃* G) (L : Subgroup G) :
    blockU (L.map f.toMonoidHom) = (blockU L).map f.toMonoidHom := by
  unfold blockU blockQ
  rw [pCoreOf_map_equiv 2 f L, Subgroup.map_commutator]

end CFSG.QuasithinUnique.A5

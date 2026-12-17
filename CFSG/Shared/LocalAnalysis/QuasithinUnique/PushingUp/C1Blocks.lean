module

public import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.Blocks
import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.C1Blocks

namespace CFSG.Quasithin.Vol2.Ch10.SecF.C10KH
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G] {B : Subgroup G}

public theorem conj_mem_blockU (ℓ : ↥B) (u : ↥(blockU B)) :
    (ℓ : G) * u * (ℓ : G)⁻¹ ∈ blockU B :=
  (Subgroup.mem_normalizer_iff.mp (C1.le_normalizer_blockU B ℓ.2) u).mp u.2

end CFSG.Quasithin.Vol2.Ch10.SecF.C10KH

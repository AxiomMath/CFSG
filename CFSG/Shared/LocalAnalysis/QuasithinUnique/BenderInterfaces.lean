module

public import CFSG.LocalAnalysis.QuasithinUnique.BenderInterfaces
public import CFSG.Quasithin.Background.A3ComponentsCore
import CFSG.Quasithin.Background.A3ComponentsAmbient

namespace CFSG.Quasithin.H13.Sec1216Lv
open CFSG.QuasithinUnique
variable {G : Type} [Group G]

public theorem cComp_of_isComponentIn [Finite G] {K H : Subgroup G} (hK : IsComponentIn K H) :
    K ∈ cComp H := by
  have h2 := map_subtype_mem_cComp (mem_cComp_top_of_isComponent hK.2)
  rwa [Subgroup.map_subgroupOf_eq_of_le hK.1] at h2

end CFSG.Quasithin.H13.Sec1216Lv

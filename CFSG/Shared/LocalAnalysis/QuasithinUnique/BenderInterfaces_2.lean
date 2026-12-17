module

public import CFSG.LocalAnalysis.QuasithinUnique.BenderInterfaces
import CFSG.LocalAnalysis.ComponentInitial.LocalComponents

namespace CFSG.Quasithin
open CFSG.Open
open CFSG.QuasithinUnique
variable {G : Type} [Group G]

public theorem isComponentIn_of_isComponentOf_aux {L X : Subgroup G} (h : IsComponentOf L X) :
    IsComponentIn L X := by
  have h1 := CFSG.Assembly.isComponentOf_iff_open.mpr h
  exact ⟨h.1, (CFSG.LocalAnalysis.ComponentInitial.isComponentOf_iff_isComponent_subgroupOf h.1).1
    h1⟩

end CFSG.Quasithin

module

public import CFSG.LocalAnalysis.ComponentClassification.PerfectAutomorphisms

public section

namespace CFSG.ComponentClassification.CentralCover

open PerfectAutomorphisms

theorem centerQuotientHom_apply_mk (L : Type*) [Group L] (α : MulAut L) (g : L) :
    centerQuotientHom L α (g : L ⧸ Subgroup.center L) = (α g : L ⧸ Subgroup.center L) :=
  onCenterQuotient_apply_mk α g

end CFSG.ComponentClassification.CentralCover

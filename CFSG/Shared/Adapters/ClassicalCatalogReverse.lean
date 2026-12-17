module

public import CFSG.Blueprint.Catalog
import CFSG.Adapters.ClassicalCatalogReverse

namespace CFSG.EvenSporadicStandard.M24Std.KForm.Mod
open CFSG
open CFSG.Open
open CFSG.Blueprint

public theorem lieModel_PSU_four_two_of_PSp_two_three {G : Type} [Group G]
    (h : LieModel G .PSp 2 3 1) : LieModel G .PSU 4 2 1 :=
  Or.inl ⟨by decide,
    CFSG.ClassicalModels.statedClassicalModel_PSU_four_two_of_PSp_two_three
      (h.statedClassicalModel (by decide))⟩

end CFSG.EvenSporadicStandard.M24Std.KForm.Mod

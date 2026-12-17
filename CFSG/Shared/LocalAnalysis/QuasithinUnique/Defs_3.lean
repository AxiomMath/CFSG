module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.Quasithin.A38c5
open CFSG.QuasithinUnique
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem isSylowTwoOf_map_iff (ι : A →* B) (hι : Function.Injective ι) (S H : Subgroup A) :
    IsSylowTwoOf (S.map ι) (H.map ι) ↔ IsSylowTwoOf S H := by
  unfold IsSylowTwoOf
  rw [Subgroup.map_le_map_iff_of_injective hι, isPGroup_map_iff ι hι]
  have : ((S.map ι).subgroupOf (H.map ι)).index = (S.subgroupOf H).index := by
    have := Subgroup.relIndex_map_map_of_injective S H hι
    exact this
  rw [this]

end CFSG.Quasithin.A38c5

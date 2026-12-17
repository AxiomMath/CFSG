module

public import CFSG.ClassicalInvolution.Asc77.WP3Hyp51
public import CFSG.ClassicalInvolution.Q3.Q3NMAut

public section

namespace CFSG.ClassicalInvolution.Q3.Q3NM

open CFSG.ClassicalInvolution.Asc77 CFSG.Assembly.LowTwoRank CFSG.LieType.Universal
  CFSG.ClassicalInvolution.Generic

section Twin

variable {H : Type} [Group H]

theorem toInducedAutOn_mem_innSubgroup (L : Subgroup H) (u : H)
    (hun : u ∈ Subgroup.normalizer (L : Set H)) (hu : u ∈ L) :
    ((toInducedAutOn L ⟨u, hun⟩ : ↥(inducedAutOn L)) : MulAut ↥L) ∈ innSubgroup ↥L := by
  refine ⟨⟨u, hu⟩, ?_⟩
  ext y
  rfl

end Twin

end CFSG.ClassicalInvolution.Q3.Q3NM

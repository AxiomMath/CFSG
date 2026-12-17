module

public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoHS.Defs
public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoHS.HarCentre

public section

set_option linter.unusedSectionVars false

namespace CFSG.EvenSporadicStandard.Solomon78

open Subgroup CFSG.EvenSporadicStandard.TwoHS

variable {G : Type} [Group G] [Finite G]

theorem central_mem_cover
    {H : Type} [Group H] {E : Subgroup H} (hE : IsHSCover H E)
    (M : CoverModel ↥E) {z : H} (hz1 : z ≠ 1) (hz : ∀ y : H, y * z = z * y) :
    ∃ hzE : z ∈ E, (⟨z, hzE⟩ : ↥E) = M.tE := by
  have hzE : z ∈ E := hE.centralizer_le (mem_centralizer_iff.2 fun y _ => hz y)
  have hcen : (⟨z, hzE⟩ : ↥E) ∈ center ↥E :=
    Subgroup.mem_center_iff.2 fun y => Subtype.ext (hz y)
  refine ⟨hzE, ?_⟩
  rcases (M.mem_center_iff hE.card_center).1 hcen with h | h
  · exact absurd (congrArg Subtype.val h) hz1
  · exact h

end CFSG.EvenSporadicStandard.Solomon78

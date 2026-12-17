module

public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7Interface2
public import CFSG.RankThree.PartTwo.Sec3.ThompsonFamilyG

namespace CFSG.RankThree.PartTwo.Sec20.SimsYKO3
open CFSG
open CFSG.HardMathSupport.Solomon.UniquenessMaximal (jOf jOneOf omegaOneZ)
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem omegaOneZ_eq_omegaG (X : Subgroup G) : omegaOneZ X = Sec3.omegaG X := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) fun x hx => Subgroup.subset_closure ?_
  · rintro x ⟨⟨c, hc, rfl⟩, h2⟩
    refine ⟨c.2, fun y hy => ?_, by rwa [pow_two] at h2⟩
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hc ⟨y, hy⟩)).symm
  · obtain ⟨hxX, hcomm, h2⟩ := hx
    refine ⟨⟨⟨x, hxX⟩, Subgroup.mem_center_iff.mpr fun y => Subtype.ext ?_, rfl⟩, ?_⟩
    · exact (hcomm y y.2).symm
    · rwa [pow_two]

end CFSG.RankThree.PartTwo.Sec20.SimsYKO3

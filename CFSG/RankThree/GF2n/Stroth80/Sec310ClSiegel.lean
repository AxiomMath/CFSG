module

public import CFSG.RankThree.GF2n.Stroth80.Sec310ClSiegelEichler
public import CFSG.RankThree.GF2n.Stroth80.Sec310ClOmegaPlusFour
public import CFSG.RankThree.GF2n.Stroth80.Sec310ClOmegaElementary
public import CFSG.RankThree.GF2n.Stroth80.Sec310ClLemmaPElem
public import CFSG.RankThree.GF2n.Stroth80.Sec310Assembly
import CFSG.Mathlib.Order.Hom.PowersetCard
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs

public section

namespace CFSG.RankThree.GF2n.Stroth80

namespace Classify

theorem siegelGenStatement_holds : SiegelGenStatement := by
  intro K V _ _ _ _ _ _ Qf h4K hQ h4 _
  rw [closure_siegel_eq_elementaryGroup hQ, orthSubgroup_eq_orthogonalGroup]
  refine commutator_orthogonalGroup_eq_elementaryGroup_of_plusTwo (fun K _ _ _ h4K => ?_) Qf
    h4K hQ h4
  obtain ⟨c, hc0, hc1⟩ := LocalAnalysis.RankThreeUC.S15.sp4e0_exists_ne_zero_one h4K
  exact commutator_orthogonalGroup_quadPlus_two K hc0 hc1

end Classify

theorem stroth310_of_mcLaughlin (h34 : Stroth34Statement) (hMcL : McLaughlinStatement) :
    Stroth310Statement :=
  stroth310_of_34 h34 (stroth310Classify_of_mcLaughlin h34 hMcL Classify.siegelGenStatement_holds)

end CFSG.RankThree.GF2n.Stroth80

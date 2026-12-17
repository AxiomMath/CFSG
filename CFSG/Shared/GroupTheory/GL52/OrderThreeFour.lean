module

public import CFSG.GroupTheory.GL52.OrderThreeFour
public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab
import CFSG.Adapters.ProjectiveSpecialLinear

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG.GroupTheory.GL52
variable {G : Type} [Group G]

public theorem isLnq_of_equiv_SL2F4 {K : Subgroup G}
    (e : K ≃* Matrix.SpecialLinearGroup (Fin 2) F4) : IsLnq 2 2 2 K :=
  ⟨⟨Nat.prime_two, by norm_num, le_rfl, by decide, by decide⟩, F4, inferInstance, inferInstance,
    card_F4.trans (by norm_num),
    ⟨e.trans (((QuotientGroup.quotientMulEquivOfEq ord3_center_SL2_F4).trans
      QuotientGroup.quotientBot).symm.trans
        (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 F4))⟩⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Sporadic.Recognition.JankoWongPSLNine

namespace CFSG.Quasithin.RonanE114

public theorem isAlt6_of_isPSL2_nine {X : Type} [Group X] (h : IsPSL 2 3 2 X) : IsAlt 6 X := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  obtain ⟨f⟩ := CFSG.Sporadic.Recognition.JankoWong.nonempty_mulEquiv_alternatingGroup_six_of_card_nine
    (F := K) (by rw [hK]; norm_num)
  exact ⟨(e.trans (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 K).symm).trans f⟩

end CFSG.Quasithin.RonanE114

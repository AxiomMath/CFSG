module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilySmall

namespace CFSG.Quasithin.HSRuLoc.Mod

public theorem nonempty_statedSL_of_isPSL {X : Type} [Group X] (h : IsPSL 3 2 1 X) :
    Nonempty (X ≃* CFSG.Assembly.LowTwoRank.StatedSL 3 (ZMod 2)) := by
  obtain ⟨-, F, _, _, hcard, ⟨e₀⟩⟩ := h
  exact ⟨(e₀.trans (CFSG.QuasithinUnique.Setup.Family.statedProjSL_equiv_of_card_two 3 F
    (by rw [hcard]; norm_num))).trans
    (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 3 (ZMod 2))⟩

end CFSG.Quasithin.HSRuLoc.Mod

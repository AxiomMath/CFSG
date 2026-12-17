module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A134EvenClassical

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem uc22p2214_two_le_pRank_sp4 {X : Type} [Group X] [Finite X] {n : ℕ} (hX : IsSp4 X n) :
    2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup X) := by
  obtain ⟨-, F, _, _, -, ⟨e⟩⟩ := CFSG.Blueprint.LieModel.statedClassicalModel hX (by decide)
  rw [CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) e]
  exact CFSG.QuasithinUnique.Vol2Native.EvenWit.two_le_pRank_three_psp le_rfl

end CFSG.LocalAnalysis.UniquenessCase.UC22

module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.LocalAnalysis.ComponentInitial.LinearThreeFourFixedNine
import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_19IdentLieAlt

namespace CFSG.Quasithin.H13.Ch4.L4316
open CFSG.Open hiding StatedSL StatedSp
open CFSG.QuasithinUnique
open CFSG.Quasithin
open scoped MatrixGroups Pointwise

open CFSG.LocalAnalysis.ComponentInitial in
public theorem two_le_pRank_three_of_isPSL {S : Type} [Group S] [Finite S] (h : IsPSL 3 2 2 S) :
    2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup S) := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
  have hK4 : Nat.card K = 4 := by rw [hK]; norm_num
  let e' : S ≃* LinearFlag.projectiveSL 3 K := e.trans (Id2519.projectiveSLEquivStatedProj 3 K).symm
  rw [CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) e']
  have hcard := LinearThreeFourFixedNine.card_map_proj_qSub hK4
  have hel := LinearThreeFourFixedNine.isElementaryAbelian_three_of_card hcard fun x hx =>
    LinearThreeFourFixedNine.pow_three_of_mem_map_proj hK4 hx
  refine CFSG.SectionRank.le_pRank (by norm_num) le_top
    ((CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 3 _).mp hel) ?_
  rw [hcard]
  norm_num

end CFSG.Quasithin.H13.Ch4.L4316

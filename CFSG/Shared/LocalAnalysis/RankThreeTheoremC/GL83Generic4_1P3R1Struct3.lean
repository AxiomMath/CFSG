module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83Generic4_1P3L34Quot
public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83Generic4_1P3R1Struct3

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem a6s_img_J_eq (x : G) (J : Subgroup G) :
    l34Img x J J =
      (r1sBar x J).map (QuotientGroup.mk' (reducedCentralizerOfJ x J).normalCore) := by
  unfold l34Img l34Hom r1sBar
  rw [Subgroup.map_map]

end CFSG.LocalAnalysis.RankThreeTheoremC

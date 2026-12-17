module

import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.KlingenSylowThree
import CFSG.RankThree.PartTwo.Sec4.Item417Res4ProofSp62
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.Quasithin.Background.TwoReduced
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs

open CFSG.AGLEmbedding CFSG.RankThree.PartTwo.Sec4.Item434Kit CFSG.Quasithin
open CFSG.RankThree.PartTwo.Sec4.Res417Four (card_W6 t6' wreathFacts_sp6 z6)
open CFSG.RankThree.PartTwo.Census.Carrier.Sp6Two (H6)

namespace KlingenSylowCentre

theorem card_center_eq_of_equiv {p : ℕ} [Fact p.Prime] {K H : Type*} [Group K] [Group H]
    [Finite K] [Finite H] (e : K ≃* H) (T : Sylow p K) (W : Sylow p H) :
    Nat.card (Subgroup.center (T : Subgroup K)) = Nat.card (Subgroup.center (W : Subgroup H)) := by
  obtain ⟨φ, hφ⟩ := KlingenSylowThree.exists_mulEquiv_map_eq e T W
  rw [← card_center_map φ, hφ]

end KlingenSylowCentre

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs

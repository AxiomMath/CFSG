module

public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.Adapters.LinearCatalog
import CFSG.Adapters.RankTwoModelTransports
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4

public theorem catalogIs_k3_of_statedSL_three {Q F : Type} [Group Q] [Field F] [Finite F]
    (h6 : Nat.card F % 6 = 1) (e : Q ≃* StatedSL 3 F) :
    catalogIs (Q ⧸ Subgroup.center Q) (k3 3) := by
  obtain ⟨q, _, hqc, ⟨φ⟩⟩ := exists_primePower_card_eq F
  have hv : (TauCeti.LieTypeIndex.A 2 q).Valid := by
    rw [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff,
      TauCeti.LieTypeIndex.isDuplicateRepresentative_iff]
    simp only [hqc]
    omega
  refine ⟨.lie ⟨.A 2 q, hv⟩, ?_, ⟨?_⟩⟩
  · show 3 = 3 ∧ q.card % 6 = 1
    rw [hqc]
    exact ⟨rfl, h6⟩
  · let e₁ : Q ≃* Matrix.SpecialLinearGroup (Fin 3) F :=
      e.trans (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 3 F).symm
    exact ((QuotientGroup.congr _ _ e₁ (Subgroup.map_center_eq e₁)).trans
      (CFSG.Adapters.RankTwoModelTransports.projectiveSpecialLinearGroupCongr (Fin 3) φ)).trans
      (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 2 q hv).symm

end CFSG.LocalAnalysis.GLTheoremA

module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83Generic4_1P3L28Defs
import CFSG.Adapters.LinearCatalog

namespace CFSG.LocalAnalysis.RankThreeTheoremC

public theorem l28_equiv_psl {K : Type} [Group K] (hK : IsRankThreeL28 K) :
    Nonempty (K ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) := by
  obtain ⟨hv, ⟨e⟩⟩ := hK
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨e.trans (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 _ hv)⟩

end CFSG.LocalAnalysis.RankThreeTheoremC

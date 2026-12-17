module

public import CFSG.Open.GeneratedCore
import CFSG.LocalAnalysis.SectionRank.PRank

namespace CFSG.AGLEmbedding.KFactProofs.Fi22Five
open CFSG.Open

public theorem glbCore_map_le {K L : Type*} [Group K] [Finite K] [Group L] [Finite L] {p : ℕ}
    (hp : p.Prime) (k : ℕ) (φ : K ≃* L) (P : Subgroup K) :
    (GLBCore p k P).map φ.toMonoidHom ≤ GLBCore p k (P.map φ.toMonoidHom) := by
  unfold GLBCore
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le ?_
  rintro N ⟨Q, hQP, hQk, rfl⟩
  rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_equiv_normalizer_eq]
  exact le_sSup ⟨Q.map φ.toMonoidHom, Subgroup.map_mono hQP,
    hQk.trans (CFSG.SectionRank.pRank_le_map hp.one_lt φ.toMonoidHom φ.injective Q), rfl⟩

end CFSG.AGLEmbedding.KFactProofs.Fi22Five

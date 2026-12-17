module

public import CFSG.Open.GeneratedCore
import CFSG.LocalAnalysis.AGLEmbeddingD2.Statements
import CFSG.LocalAnalysis.PreuniquenessRankFour.Nongeneration

namespace CFSG.AGLEmbedding.CoreD2
open CFSG.Open
variable {X : Type*} [Group X]

public theorem glbCore_le_comap_conj [Finite X] (p k : ℕ) (hp : p.Prime) {P P' : Subgroup X} (l : X)
    (h : P.map (MulAut.conj l).toMonoidHom = P') :
    GLBCore p k P ≤ (GLBCore p k P').comap (MulAut.conj l).toMonoidHom := by
  refine (CFSG.PreuniquenessRankFour.Helpers.fullCore_le_iff p k _ _).mpr fun Q hQ hrank => ?_
  intro n hn
  rw [Subgroup.mem_comap]
  refine CFSG.AGLEmbeddingD2.normalizer_le_glbCore p k (Q := Q.map (MulAut.conj l).toMonoidHom)
    (by rw [← h]; exact Subgroup.map_mono hQ) ?_ ?_
  · rwa [CFSG.PreuniquenessRankFour.Helpers.pRank_map_of_injective p hp _
      (MulAut.conj l).injective Q]
  · exact Subgroup.le_normalizer_map (MulAut.conj l).toMonoidHom ⟨n, hn, rfl⟩

end CFSG.AGLEmbedding.CoreD2

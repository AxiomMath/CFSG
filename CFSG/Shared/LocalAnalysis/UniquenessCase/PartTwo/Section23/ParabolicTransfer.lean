module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KAdj.OmegaPlusModel
public import CFSG.LocalAnalysis.UniquenessCase.UC22S20
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.ParabolicTransfer
import CFSG.RankThree.PartTwo.Sec18.Components

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KTab23cNine
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22.KAdjE
open CFSG.AGLEmbedding.LeviBlock

public lemma map_mem_inf_borel {K : Type} [Field K] [Finite K] [CharP K 2]
    {t : ↥(StatedOmega (StatedQuadPlus 3 K))}
    (ht : t ∈ Hinf (omegaPlusQAlpha K) ⊓ omegaPlusQZero K) :
    omegaPlusEmb K t ∈ Hinf (plusFlagStab K 3 ({2, 3} : Finset ℕ)) ⊓
      plusFlagStab K 3 ({1} : Finset ℕ) := by
  have : Finite (PlusLin K) :=
    Finite.of_injective
      (fun g : PlusLin K => (g : (Fin 3 ⊕ Fin 3 → K) → (Fin 3 ⊕ Fin 3 → K)))
      DFunLike.coe_injective
  refine ⟨?_, ?_⟩
  · have h1 : omegaPlusEmb K t ∈ (Hinf (omegaPlusQAlpha K)).map (omegaPlusEmb K) :=
      Subgroup.mem_map.mpr ⟨t, ht.1, rfl⟩
    rw [Hinf_map (omegaPlusEmb K) (omegaPlusQAlpha K)] at h1
    exact CFSG.RankThree.PartTwo.Sec18.inSubgroup_perfectResidual_mono
      (map_omegaPlusQAlpha_le K) h1
  · have h2 : omegaPlusEmb K t ∈ (omegaPlusQZero K).map (omegaPlusEmb K) :=
      Subgroup.mem_map.mpr ⟨t, ht.2, rfl⟩
    rwa [map_omegaPlusQZero K] at h2

end CFSG.LocalAnalysis.UniquenessCase.UC22.KTab23cNine

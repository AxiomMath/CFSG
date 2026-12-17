module

public import CFSG.LocalAnalysis.UniquenessCase.UCFront07
import CFSG.LocalAnalysis.UniquenessCase.UC6C636a

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (Data Bar2 IsSpor Opp)
open CFSG.LocalAnalysis.UniquenessCase.UC22.F07 (R71 R72 Sec7Hyp ImageModK QuotK7 PPrimeCoreIn)
open scoped commutatorElement

public theorem r887_imageModK_opp_normal {G : Type} [Group G] [Finite G] {p : ℕ}
    {H : Subgroup G} : (ImageModK p H (Opp p H)).Normal := by
  have hOppH : ((Opp p H).subgroupOf H).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hg : (g : G) ∈ Subgroup.normalizer (Opp p H : Set G) :=
      CFSG.LocalAnalysis.UniquenessCase.UC6.mem_normalizer_Opp_uc6
        (Subgroup.le_normalizer g.2) p
    exact (Subgroup.mem_normalizer_iff.mp hg n).mp hn
  have h := hOppH.map (QuotientGroup.mk' (CFSG.pPrimeCore p ↥H))
    (QuotientGroup.mk'_surjective _)
  simpa [ImageModK] using h

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

module

public import CFSG.Open.GLADefs
import CFSG.HardMathSupport.Solomon.Coordinator.I2_5
import CFSG.LocalAnalysis.GLTheoremA.Lemma44

namespace CFSG.LocalAnalysis.GLTheoremA.S12
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_glaLayer' {X : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (X : Set G)) :
    g ∈ Subgroup.normalizer (GLALayer X : Set G) := by
  have hle : ∀ g ∈ Subgroup.normalizer (X : Set G), GLBConj g (GLALayer X) ≤ GLALayer X := by
    intro g hg
    refine (Subgroup.map_le_iff_le_comap).2 (sSup_le fun J hJ => ?_)
    rw [← Subgroup.map_le_iff_le_comap]
    exact le_sSup (CFSG.HardMathSupport.Solomon.Coordinator.i25_isComponentOf_gLBConj hJ hg)
  rw [mem_normalizer_iff_gLBConj_eq]
  refine le_antisymm (hle g hg) ?_
  have h := gLBConj_mono (g := g) (hle g⁻¹ (Subgroup.inv_mem _ hg))
  rwa [gLBConj_gLBConj, inv_mul_cancel, gLBConj_one] at h

end CFSG.LocalAnalysis.GLTheoremA.S12

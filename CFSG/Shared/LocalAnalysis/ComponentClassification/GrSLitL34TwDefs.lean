module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34TwDefs
import CFSG.LocalAnalysis.ComponentClassification.PSL3FourInvolutions

namespace CFSG.ComponentClassification.GrSLit.L34Tw.Good
open CFSG
open Subgroup
open CFSG.ComponentClassification.PSL3Four

public theorem conj_mem_ssS {c x : WrE} (hc : c ∈ wrR)
    (hx : x ∈ ssS) : c * x * c⁻¹ ∈ ssS := by
  rcases c with ⟨ca, cb, ce⟩
  rcases x with ⟨xa, xb, xe⟩
  obtain ⟨hxe, hxa, hxb⟩ := mem_ssS.mp hx
  obtain ⟨hca, hcb⟩ := Map.mem_wrR_iff.mp hc
  simp only at hxe hxa hxb hca hcb
  subst hxe
  cases ce
  · show (⟨ca * xa * ca⁻¹, cb * xb * cb⁻¹, false⟩ : WrE) ∈ ssS
    exact mem_ssS.mpr ⟨rfl, conj_mem_S hca hxa, conj_mem_S hcb hxb⟩
  · show (⟨cb * xb * cb⁻¹, ca * xa * ca⁻¹, false⟩ : WrE) ∈ ssS
    exact mem_ssS.mpr ⟨rfl, conj_mem_S hcb hxb, conj_mem_S hca hxa⟩

end CFSG.ComponentClassification.GrSLit.L34Tw.Good

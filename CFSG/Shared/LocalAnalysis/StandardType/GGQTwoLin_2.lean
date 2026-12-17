module

public import CFSG.LocalAnalysis.StandardType.GGQTwoLin
public import CFSG.LocalAnalysis.StandardType.GGTypeABstarFarProofLin

namespace CFSG.StandardType

public lemma ggHAP_isLinRefl_of_isReflLin {H : Type} [AddCommGroup H] [Module (ZMod 3) H]
    {t : H ≃ₗ[ZMod 3] H} (h : IsReflLin t) : IsLinRefl t := by
  obtain ⟨c, φ, hφ, rfl⟩ := h
  exact ⟨c, φ, hφ, fun v => by rw [Module.reflection_apply]⟩

end CFSG.StandardType

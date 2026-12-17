module

public import CFSG.LocalAnalysis.StandardType.GGQTwoTransport
public import CFSG.LocalAnalysis.StandardType.GGSecFiveRMModuleDefs
import CFSG.LocalAnalysis.StandardType.GGDepARefl

namespace CFSG.StandardType

public theorem ggQ2s08at_linRefl_conj {V V' : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup V'] [Module (ZMod 3) V'] (κ : V ≃ₗ[ZMod 3] V')
    {T : V ≃ₗ[ZMod 3] V} (h : GGLinRefl T) : GGLinRefl (ggLinConj κ T) := by
  rw [ggDepA_linRefl_iff (p := 3) (by norm_num : (3 : ℕ) ≠ 2)] at h ⊢
  obtain ⟨c, f, hcf, hT⟩ := h
  refine ⟨κ c, f.comp κ.symm.toLinearMap, ?_, fun v => ?_⟩
  · change f (κ.symm (κ c)) = 2
    rw [LinearEquiv.symm_apply_apply]
    exact hcf
  · rw [ggQ2xT_apply, hT (κ.symm v)]
    change κ (κ.symm v - f (κ.symm v) • c) = v - f (κ.symm v) • κ c
    simp only [map_sub, map_smul, LinearEquiv.apply_symm_apply]

end CFSG.StandardType

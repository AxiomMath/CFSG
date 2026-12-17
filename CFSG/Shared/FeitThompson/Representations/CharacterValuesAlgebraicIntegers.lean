module

public import CFSG.FeitThompson.Representations.ClassFunctionInnerProductNorms
import CFSG.FeitThompson.Representations.CharacterValuesAlgebraicIntegers

namespace CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem isIntegral_of_mem_span_Irr [Finite G] {f : G → ℂ}
    (hf : f ∈ Submodule.span ℤ (Irr G)) (x : G) : IsIntegral ℤ (f x) := by
  have h : f ∈ Submodule.comap (LinearMap.proj x (R := ℤ) (φ := fun _ : G => ℂ))
      ((integralClosure ℤ ℂ).toSubmodule.restrictScalars ℤ) := by
    refine Submodule.span_le.2 ?_ hf
    rintro χ hχ
    obtain ⟨V, -, rfl⟩ := mem_Irr.1 hχ
    exact FDRep.isIntegral_character V x
  exact h

end CFSG.FeitThompson

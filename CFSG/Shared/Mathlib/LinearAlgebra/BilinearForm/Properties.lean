module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import CFSG.Mathlib.LinearAlgebra.BilinearMap

namespace CFSG.RankThree.GF2n.Smith81.LinGamma
open Module
variable {K : Type*} {E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

omit [FiniteDimensional K E] in
public theorem nondeg_of (B : LinearMap.BilinForm K E) (hK2 : (2 : K) = 0) (halt : ∀ e, B e e = 0)
    (hnd : ∀ e, (∀ f, B e f = 0) → e = 0) : B.Nondegenerate :=
  ⟨hnd, fun e he => hnd e fun f => by rw [B_symm B hK2 halt]; exact he f⟩

end CFSG.RankThree.GF2n.Smith81.LinGamma

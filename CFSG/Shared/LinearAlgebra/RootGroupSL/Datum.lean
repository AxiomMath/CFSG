module

public import CFSG.LinearAlgebra.RootGroupSL.Datum

namespace CFSG.LinearAlgebra.RootGroupSL
variable {k : Type} {E : Type} [Field k] [Field E] [Algebra k E]

public lemma mulLeftEquiv_symm_apply (s : Eˣ) (x : E) :
    (mulLeftEquiv k s).symm x = ((s⁻¹ : Eˣ) : E) * x := by
  apply (mulLeftEquiv k s).injective
  rw [LinearEquiv.apply_symm_apply, mulLeftEquiv_apply]
  rw [← mul_assoc, Units.mul_inv, one_mul]

end CFSG.LinearAlgebra.RootGroupSL

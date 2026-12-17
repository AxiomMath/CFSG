module

public import CFSG.LinearAlgebra.RootGroupSL.Datum
public import Mathlib.RingTheory.Norm.Defs
import CFSG.LinearAlgebra.RootGroupSL.FpfArith

namespace CFSG.LinearAlgebra.RootGroupSL
variable {k : Type} {E : Type} [Field k] [Field E] [Algebra k E]

public lemma det_mulLeftEquiv (s : Eˣ) :
    ((LinearEquiv.det (mulLeftEquiv k s) : kˣ) : k) = Algebra.norm k (s : E) :=
  det_mulLeft_eq_norm (mulLeftEquiv k s) (s : E) (UCasesStep.mulLeftEquiv_toLinearMap s)

end CFSG.LinearAlgebra.RootGroupSL

namespace CFSG.LinearAlgebra.RootGroupSL.UCasesStep
variable {k : Type} {E : Type} [Field k] [Field E] [Algebra k E] [Finite k] [Finite E] [CharP k 2]

omit [Finite k] [Finite E] [CharP k 2] in
public lemma det_mulLeftEquiv_eq_one (s : Eˣ) (hs : Algebra.norm k (s : E) = 1) :
    LinearEquiv.det (mulLeftEquiv k s) = 1 := by
  apply Units.ext
  simpa using (det_mulLeft_eq_norm (mulLeftEquiv k s) (s : E)
    (mulLeftEquiv_toLinearMap s)).trans hs

end CFSG.LinearAlgebra.RootGroupSL.UCasesStep

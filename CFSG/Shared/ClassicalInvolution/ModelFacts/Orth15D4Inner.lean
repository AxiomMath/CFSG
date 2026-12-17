module

public import CFSG.ClassicalInvolution.ModelFacts.Orth15TwinT
import CFSG.ClassicalInvolution.ModelFacts.Orth15D4Inner
import CFSG.ClassicalInvolution.ModelFacts.Orth15RInnerSL
import CFSG.ClassicalInvolution.ModelFacts.Orth15RSpModel
import CFSG.ClassicalInvolution.ModelFacts.Orth15RSuModel

namespace CFSG.ClassicalInvolution.Asc77.T7K

public theorem twinSmallInner_K (p : ℕ) [Fact p.Prime] : TwinSmallInner p :=
  twinSmallInner_of_rows (twinSmallInnerSp p) (twinSmallInnerSL p) (twinSmallInnerSU p)
    (CFSG.ClassicalInvolution.G2D4Models.Twin.twinSmallInnerD4 p)

end CFSG.ClassicalInvolution.Asc77.T7K

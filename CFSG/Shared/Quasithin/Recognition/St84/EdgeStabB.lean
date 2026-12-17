module

public import CFSG.Quasithin.EmptyFaithful.S1421F112
public import CFSG.Quasithin.Recognition.St84.Hyp
import CFSG.Quasithin.Recognition.St84.EdgeStabB

namespace CFSG.Quasithin.St84.Setup
open SimpleGraph
open scoped Pointwise commutatorElement
variable {V : Type*} {G : Type} [Group G] [MulAction G V] {Γ : SimpleGraph V}

public theorem isL2Quot_L (X : Setup Γ G) (i : ℤ) :
    IsL2Quot (X.n i) (oTwoQuot ↥(X.L i)) :=
  (X.hyp.isLocL2_oTwoPrime (X.vert i)).quot

end CFSG.Quasithin.St84.Setup

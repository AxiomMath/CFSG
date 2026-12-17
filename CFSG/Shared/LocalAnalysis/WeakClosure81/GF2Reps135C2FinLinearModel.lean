module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.LayerBin
public import CFSG.LocalAnalysis.WeakClosure81.GF2Reps135C2FinLinearModel

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.QuasithinUnique.Setup.Layer

public theorem c2sltwo_binPsi_eq_mulAutLinear {W : Type} [CommGroup W]
    [Module (ZMod 2) (Additive W)] (a : MulAut W) (w : Additive W) :
    binPsi ((MulEquiv.multiplicativeAdditive W).symm) a w = mulAutLinear a w := by
  rw [binPsi_apply, mulAutLinear_apply]
  simp

end CFSG.LocalAnalysis.WeakClosure81

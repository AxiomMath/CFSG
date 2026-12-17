module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherConjAutInner

namespace CFSG.GH74.Generic.BProg.B2.T4.T4OutCore
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {K : Type} [Field K] {n : ℕ}

public theorem conjAut_mem_inner_of_det {C : GL (Fin n) K} {y : Kˣ}
    (hC : GeneralLinearGroup.det C = y ^ n) :
    conjAut n K C ∈ (MulAut.conj : projectiveSL n K →* MulAut (projectiveSL n K)).range :=
  CFSG.LocalAnalysis.ComponentInitial.LinearFlag.conjAut_mem_range_conj_of_det_eq_pow hC

end CFSG.GH74.Generic.BProg.B2.T4.T4OutCore

module

public import CFSG.Monster.B.Cbar.FourGroupSpin
public import CFSG.Monster.B.Rep4371.Bits
import CFSG.Monster.B.TwoA.Census.CosetCert

namespace CFSG.Monster.B.TwoA.Sp8
open CFSG.Monster
open CFSG.Monster.Code
open CFSG.Monster.Spin
open CFSG.Monster.SpinLattice
open CFSG.Monster.B
open CFSG.Monster.B.Rep4371

public theorem pauliQ_omega : pauliQ (false, 63, 0) = wQ := by
  rw [pauliQ, wQ, XQ_eq]
  congr 1
  refine SpinCoord.ext rfl ?_ ?_
  · rw [toSC_a, pauli_a, ← ΩC_eq_toC]
  · rw [toSC_δ, pauli_d, ΩC_eq_toC, thetaD_toC]
    rfl

end CFSG.Monster.B.TwoA.Sp8

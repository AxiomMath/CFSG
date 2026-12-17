module

public import CFSG.LieType.Multipliers.U62BridgeInputs
import Certificates.Kernel.Misc.Coset.C10015

namespace CertificateChecks.KernelMiscCoset.C10015
open CFSG.KC.MiscCoset
open CFSG.LieType.Multipliers
open CFSG.LieType.Multipliers.U62
open CFSG.F4.Native
set_option maxRecDepth 100000

public theorem bridge : bridgeCheck = true := by
  rw [bridge_eq, hR, hX, hY]
  exact T46W.pointK_sound CFSG.KD.Misc.Unitary.hU CFSG.KD.Misc.T46.pts CFSG.KD.Misc.T46.genAll
    letters fun x hx => Act.allR_spec CFSG.KAct.XT46W.all x (Nat.zero_le x) (by omega)

end CertificateChecks.KernelMiscCoset.C10015

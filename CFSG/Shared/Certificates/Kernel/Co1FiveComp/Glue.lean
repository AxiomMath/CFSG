module

public import CFSG.Sporadic.Schreier.Co1ThreeLocalInputs
public import Certificates.Data.Co1FiveComp
import Certificates.Kernel.Co1FiveComp.Glue
import Certificates.Kernel.Co1FiveL.GlueT

namespace CertificateChecks.KernelCo1FiveComp
open CFSG.Sporadic.Co1Schreier
open CFSG.Sporadic.Co1.TwoBNative
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1F
open Timmesfeld.Co1Five
open Timmesfeld.Co1FiveComp
open CertificateChecks.KernelCo1FiveK
set_option maxRecDepth 400000

public theorem compOK_eq_true :
    compOK CFSG.Sporadic.Co1Schreier.Native.aR CFSG.Sporadic.Co1Schreier.Native.bR = true := by
  have h4 := cenOK_true
  rw [KernelCo1FiveL.gRows_eq] at h4
  unfold compOK
  dsimp only
  rw [dag_eq5]
  dsimp only
  rw [part2, beq_self_eq_true, part3, h4, a5OK_true]
  rfl

end CertificateChecks.KernelCo1FiveComp

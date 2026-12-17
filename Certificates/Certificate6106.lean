module

public import CFSG.Sporadic.Recognition.McLASThreeLocalInputs
public meta import CFSG.Sporadic.Recognition.McLASThreeLocalInputs
import Certificates.Kernel.Sporadic.OddCore.McLTH

public section

open CFSG.Sporadic.Recognition.McLAS

namespace CertificateChecks.Batch6106

open CFSG.Sporadic.Recognition.McLAS

open CertificateChecks.KernelSpor.McLTK

end CertificateChecks.Batch6106

namespace Certificates

open CertificateChecks

open CFSG.Sporadic.Recognition.McLAS in
theorem certificate6106 : (threeEnumCheck = true) ∧ (gxCheck = true) ∧ (rInTCheck = true) ∧
    (rNormalCheck = true) ∧ (sylowIntCheck = true) ∧ (rStructCheck = true) ∧
    (aStructCheck = true) ∧ (aInvCheck = true) ∧ (weakCheck = true) ∧ (thompsonCheck = true) := by
  exact ⟨KernelSpor.McLTK.threeEnum_ok, KernelSpor.McLTK.gx_ok, KernelSpor.McLTK.rInT_ok,
    KernelSpor.McLTK.rNormal_ok, KernelSpor.McLTK.sylowInt_ok, KernelSpor.McLTK.rStruct_ok,
    KernelSpor.McLTK.aStruct_ok, KernelSpor.McLTK.aInv_ok, KernelSpor.McLTK.weak_ok,
    KernelSpor.McLTK.thompson_ok⟩

end Certificates

module

public import CFSG.Sporadic.Recognition.McLASThreeLocalInputs
public import Certificates.Data.GH74.McLSylowThree
import Certificates.Kernel.Sporadic.OddCore.McLTwoF

public section

open CFSG.Sporadic.Recognition.McLAS CFSG.Sporadic.Th.Native

namespace CertificateChecks.Batch5186

open CFSG.Sporadic.Recognition.McLAS CFSG.Sporadic.Th.Native

end CertificateChecks.Batch5186

namespace Certificates

open CertificateChecks

open CFSG.Sporadic.Recognition.McLAS CFSG.Sporadic.Th.Native in
theorem certificate5186 : subEnumOK 275 200 128 CFSG.Sporadic.SmallOddCore.mclSift sylTwoGens = true ∧
    sylTwoEnum.all (fun e => CFSG.Sporadic.Th.Native.invOK 275 e (CFSG.Sporadic.Th.Native.invT 275 e)) = true := by
  exact ⟨KernelSpor.McLTwo.sub_ok, KernelSpor.McLTwo.inv_ok⟩

end Certificates

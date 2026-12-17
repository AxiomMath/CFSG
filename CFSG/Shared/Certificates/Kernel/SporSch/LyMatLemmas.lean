module

public import CFSG.Certificates.Kernel.SporSch.LyMatLemmas
public import CFSG.Sporadic.He.FpSpec

namespace CertificateChecks.KernelLyThree
open CFSG.KS.Ord

public theorem toMat_U (X : ℕ) : CFSG.Sporadic.He.Native.toMat 5 111
    (CFSG.KS.SporSch.LyM.unpackL 111 12 1332 X) = ordMat 5 111 12 1332 X := by
  ext i j
  rw [CFSG.Sporadic.He.Native.toMat_apply, CFSG.KS.SporSch.LyM.unpackL_get i.isLt j.isLt]
  unfold ordMat
  rfl

end CertificateChecks.KernelLyThree

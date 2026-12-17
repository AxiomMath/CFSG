module

public import Certificates.Kernel.MonsterB.IndCentral
import Certificates.Kernel.MonsterB.IndOrbGlue

namespace CertificateChecks.Batch3036
open CFSG.Monster.B.Fischer
open CFSG.KLie.CT
open CertificateChecks.KernelMonB
open CertificateChecks.KernelMonB.IndOrbGlue
open CFSG.Monster.B.Fischer
open CFSG.KLie.CT
open CertificateChecks.KernelMonB
open CertificateChecks.KernelMonB.IndOrbGlue

public theorem central_get {y : ℕ} (hy : y < 3510) : indCentral[y]! = fget (ICe.F 0) y 12 := by
  have h := CFSG.KC.Misc.HexFlat.hexTable3_sound ICe.all 0 (by norm_num)
  rw [← ICe.eq, Nat.mul_zero] at h
  change (hexTable3 3510 0 indCentralHex)[y]! = _
  rw [h, CFSG.KS.SporSch.unpack_getT hy, pg_eq]

end CertificateChecks.Batch3036

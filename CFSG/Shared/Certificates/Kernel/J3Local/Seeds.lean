module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Certificates.Kernel.Co1F2Sound
public import Certificates.Data.CFSGNative.SectionRank.F2
public import Certificates.Kernel.J3Local.Seeds

namespace CertificateChecks.KernelJ3L
open CFSG.SectionRank.Native
open CFSG.Blueprint
set_option maxRecDepth 400000

public theorem j3B : (ops2 80).decode NativeSporadic.J3Seed2 = CFSG.KC.Co1F2.unpackR 80 JB.M := by
  rw [JB.eq]
  exact CFSG.KC.Co1F2.bind_sound JB.bind

end CertificateChecks.KernelJ3L

namespace CertificateChecks.KernelJ3L
open CFSG.SectionRank.Native
open CFSG.Blueprint
set_option maxRecDepth 400000

public theorem j3A : (ops2 80).decode NativeSporadic.J3Seed1 = CFSG.KC.Co1F2.unpackR 80 JA.M := by
  rw [JA.eq]
  exact CFSG.KC.Co1F2.bind_sound JA.bind

end CertificateChecks.KernelJ3L

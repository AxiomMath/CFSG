module

public import Certificates.Kernel.Census.Co2R.Sub
public import CFSG.Certificates.Kernel.Common.EachTrue
import all Certificates.Kernel.Census.Co2R.Data
import all Certificates.Data.Kernel.Census.PackedConj
import all Certificates.Data.Kernel.Census.Packed
import all CFSG.Certificates.Kernel.Enum.Defs
import all Init.Data.Range.Basic
import CFSG.Certificates.Kernel.Common.Harness

public section

#kc_each CertificateChecks.KernelCensus.Co2R.Z kq
  (fun k => CertificateChecks.KernelCensus.Co2R.invChunk 32 CertificateChecks.KernelCensus.Co2R.Z.r 4096 k) 48 64


namespace CertificateChecks.KernelCensus.Co2R.Z

open CFSG.KC.Census CertificateChecks.KernelCensus.Co2R

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem kI12 : invChunk 32 r 16384 12 = true :=
  invChunk_four 12 (Nat.le_trans (by decide) Z.wtLen) kq48 kq49 kq50 kq51
theorem kI13 : invChunk 32 r 16384 13 = true :=
  invChunk_four 13 (Nat.le_trans (by decide) Z.wtLen) kq52 kq53 kq54 kq55
theorem kI14 : invChunk 32 r 16384 14 = true :=
  invChunk_four 14 (Nat.le_trans (by decide) Z.wtLen) kq56 kq57 kq58 kq59
theorem kI15 : invChunk 32 r 16384 15 = true :=
  invChunk_four 15 (Nat.le_trans (by decide) Z.wtLen) kq60 kq61 kq62 kq63

theorem kI3 : (List.range' 12 4).all (invChunk 32 r 16384) = true :=
  CertificateChecks.KernelCensus.Co2R.all_range'_four' kI12 kI13 kI14 kI15

end CertificateChecks.KernelCensus.Co2R.Z

end

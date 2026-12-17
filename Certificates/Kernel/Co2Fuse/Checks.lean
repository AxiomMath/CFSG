module

public import Certificates.Kernel.Co2Fuse.BlkA
public import Certificates.Kernel.Co2Fuse.BlkB
public import Certificates.Kernel.Co2Fuse.BlkC
public import Certificates.Kernel.Co2Fuse.BlkD
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases
import CFSG.Mathlib.Data.Bool.Basic

public section

namespace CertificateChecks.KernelSpor.Co2Fuse

open CFSG.KC.Co2InvS CFSG.KC.Co2Fuse CertificateChecks.KernelSpor.Co2Syl

theorem fuses : ∀ b < 1024, fuseB E3.CF PT CI CA (RP 0) (RP 2) CNT 65536 b = true :=
  CFSG.slices (m := 4) fun s hs => by
    interval_cases s
    exacts [fusea, fuseb, fusec, fused]

theorem totC9 : Nat.beq (cntTotal CNT 0 16) 32 = true := by quickRfl
theorem totCB9 : Nat.beq (cntTotal CNT 1 16) 68 = true := by quickRfl
theorem totB9C : Nat.beq (cntTotal CNT 2 16) 36 = true := by quickRfl

end CertificateChecks.KernelSpor.Co2Fuse

end

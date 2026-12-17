
module

public import CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.M12CoverRowBase
import all CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.M12CoverRowBase

public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverList
public import CFSG.Alternating.Multipliers.Small
public import CFSG.Sporadic.Bridge.M12
import all CFSG.Sporadic.Bridge.M12
import Certificates.Kernel.Multipliers.M12Cov

public section

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator

open CFSG.Blueprint CFSG.RankThree.PerfectCover CFSG.Alternating.Multipliers

theorem nativeRow_M12 :
    Nat.card (hopfMultiplier (NativeSporadic.Carrier .M12)) = sporadicMultiplierOrder .M12 :=
  (multiplier_cyclic_of_bounds M12Cover.isPresentation_g12 M12Cover.m12Comm
    M12Cover.lift_m12CommWord (N := 2) M12Cover.lift_m12R3
    CertificateChecks.KernelM12Cov.bounds.1 CertificateChecks.KernelM12Cov.bounds.2.1
    CertificateChecks.KernelM12Cov.bounds.2.2
    (by have := CFSG.Sporadic.Bridge.M12.le_card_native; omega)).2

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator

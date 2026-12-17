
module

public import CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.J2CoverRowBase
import all CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.J2CoverRowBase

public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverList
public import CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator.PrimaryCells
public import CFSG.Alternating.Multipliers.Small
public import CFSG.Sporadic.Bridge.J2
import all CFSG.Sporadic.Bridge.J2
import Certificates.Kernel.Multipliers.J2Cov
import CFSG.Shared.RankThree.PerfectCover.HopfFormula

public section

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator

open CFSG.Blueprint CFSG.RankThree.PerfectCover CFSG.Alternating.Multipliers

theorem card_hopfMultiplier_seedGroup :
    Nat.card (hopfMultiplier CFSG.Sporadic.Bridge.J2.seedGroup) = 2 :=
  (multiplier_cyclic_of_bounds J2Cover.isPresentation_gJ2 J2Cover.j2Comm
      J2Cover.lift_j2CommWord (N := 2) J2Cover.lift_j2R3
      CertificateChecks.KernelJ2Cov.bounds.1 CertificateChecks.KernelJ2Cov.bounds.2.1
      CertificateChecks.KernelJ2Cov.bounds.2.2
      (by have := CFSG.Sporadic.Bridge.J2.le_card_seedGroup; omega)).2

theorem nativeRow_J2 :
    Nat.card (hopfMultiplier (NativeSporadic.Carrier .J2)) = sporadicMultiplierOrder .J2 := by
  have h1 : Nat.card (hopfMultiplier NativeSporadic.J2) =
      Nat.card (hopfMultiplier CFSG.Sporadic.Bridge.J2.seedGroup) :=
    OddStandard.ONanRec.B2.card_hopfMultiplier_congr CFSG.Sporadic.Bridge.J2.nativeEquiv
  exact h1.trans card_hopfMultiplier_seedGroup

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator

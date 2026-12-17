module

public import CFSG.Sporadic.Recognition.Co2Multiplier
public import CFSG.Sporadic.Recognition.McLMultiplierCert
public import Certificates.Certificate24011
import Certificates.Kernel.Co2Mult.Bound
import Certificates.Kernel.Co2Mult.Tab
import Certificates.Kernel.McLMult.Facts

public section

namespace CFSG.Sporadic.Recognition.Co2Multiplier

open CFSG.CosetTable CFSG.LieType.Multipliers CFSG.Open

theorem card_PG_mclCover_of_certificate :
    Finite (PG 6 McLMultiplier.mclCover) ∧ Nat.card (PG 6 McLMultiplier.mclCover) = 2694384000 :=
  card_PG_mclCover McLMultiplier.isPresentation_mclGen_of_certificate
    McLMultiplier.lift_mclCommW_of_certificate CertificateChecks.KernelMcLMult.card_mclCover_le
    CertificateChecks.KernelMcLMult.three_dvd_orderOf_mclR0

theorem card_center_dvd_three_of_certificate
    {Q : Type} [Group Q] (hQ : Group.IsPerfect Q)
    (e : Q ⧸ Subgroup.center Q ≃* CFSG.Blueprint.NativeSporadic.Co2) :
    Nat.card (Subgroup.center Q) ∣ 3 :=
  card_center_dvd_three CertificateChecks.KernelCo2Mult.tab CFSG.Sporadic.Recognition.McLMultiplier.card_presentedGroup_le_of_certificate card_PG_mclCover_of_certificate
    CertificateChecks.KernelCo2Mult.cover_index hQ e

end CFSG.Sporadic.Recognition.Co2Multiplier

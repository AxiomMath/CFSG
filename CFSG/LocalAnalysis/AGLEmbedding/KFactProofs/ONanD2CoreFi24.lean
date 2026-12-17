module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreSound
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
import Certificates.Kernel.MatCert.F24Core.Glue
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreFi24SevenData
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreSplit

public section

namespace CFSG.AGLEmbeddingD2

open CFSG.SectionRank CFSG.Blueprint CFSG.AGLEmbedding.R3 CFSG.Open

/-- The carrier of `Fi24'` is finite, as a global instance so that the theorem below
does not have to assume it. -/
instance ONanD2CoreFi24_finiteCarrierFi24Prime : Finite (NativeSporadic.Carrier .Fi24Prime) :=
  inferInstanceAs (Finite NativeSporadic.Fi24prime)

theorem glbCore_Fi24Prime_seven :
    ∀ S : Sylow 7 (NativeSporadic.Carrier .Fi24Prime),
      GLBCore 7 2 (S : Subgroup (NativeSporadic.Carrier .Fi24Prime)) = ⊤ := by
  intro S
  exact glbCore_two_eq_top_of_coreGenCheck (spec3 781) (D := CoreFi247.spec)
    (by show Nat.Prime 7; norm_num)
    (coreGenCheck_of_split _ _ _ _ _ _ CoreFi247.cutA CoreFi247.cutB
      CertificateChecks.KernelMC.F24C.part1 CertificateChecks.KernelMC.F24C.part2
      CertificateChecks.KernelMC.F24C.part3) S

end CFSG.AGLEmbeddingD2

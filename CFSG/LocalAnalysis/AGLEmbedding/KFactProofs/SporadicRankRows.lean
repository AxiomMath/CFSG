module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.SporadicCarrierFinite
public import CFSG.LocalAnalysis.SectionRank.PRank
import Certificates.Kernel.LocalQT.SR.Co2
import Certificates.Kernel.LocalQT.SR.Co3
import Certificates.Kernel.LocalQT.SR.J3
import Certificates.Kernel.LocalQT.SR.McL
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
public import Certificates.Data.CFSGNative.SectionRank.Co2
public meta import Certificates.Data.CFSGNative.SectionRank.Co2
public import Certificates.Data.CFSGNative.SectionRank.Co3
public meta import Certificates.Data.CFSGNative.SectionRank.Co3
public import Certificates.Data.CFSGNative.SectionRank.J3
public meta import Certificates.Data.CFSGNative.SectionRank.J3
public import Certificates.Data.CFSGNative.SectionRank.McL
public meta import Certificates.Data.CFSGNative.SectionRank.McL

public section

namespace CFSG.AGLEmbedding

open CFSG.Blueprint CFSG.Open

theorem three_le_pRank_J3_three :
    3 ≤ pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .J3)) := by
  obtain ⟨E, hE, hc⟩ := CertificateChecks.KernelLocalQT.j3_elem
  exact CFSG.SectionRank.le_pRank (by norm_num) le_top hE hc

theorem three_le_pRank_McL_three :
    3 ≤ pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .McL)) := by
  obtain ⟨E, hE, hc⟩ := CertificateChecks.KernelLocalQT.mcl_elem
  exact (by norm_num : 3 ≤ 4).trans (CFSG.SectionRank.le_pRank (by norm_num) le_top hE hc)

theorem three_le_pRank_Co3_three :
    3 ≤ pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Co3)) := by
  obtain ⟨E, hE, hc⟩ := CertificateChecks.KernelLocalQT.co3_elem
  exact (by norm_num : 3 ≤ 4).trans (CFSG.SectionRank.le_pRank (by norm_num) le_top hE hc)

theorem three_le_pRank_Co2_three :
    3 ≤ pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Co2)) := by
  obtain ⟨E, hE, hc⟩ := CertificateChecks.KernelLocalQT.co2_elem
  exact (by norm_num : 3 ≤ 4).trans (CFSG.SectionRank.le_pRank (by norm_num) le_top hE hc)

end CFSG.AGLEmbedding

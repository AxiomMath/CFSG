module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.Eight7xK335HNorm
import CFSG.Sporadic.He
import CFSG.Mathlib.GroupTheory.ExtraspecialLines
import Certificates.Kernel.LocalQT.SR.HeLocal
import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsFp
import Certificates.Certificate8019
import Certificates.Data.CFSGNative.SectionRank.HeLocal
meta import Certificates.Data.CFSGNative.SectionRank.HeLocal

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8


theorem k335SporNormAt_He : K335SporNormAt .He := by
  intro X _ _ hX S Q hS hQS hQ
  obtain ⟨e⟩ := hX
  obtain ⟨x, y, h, hx, hy, -, hzx, hzy, hcard, hhx, hhy, -⟩ :=
    CertificateChecks.KernelLocalQT.he_sylow3
  have hn : (4030387200 : ℕ) = 3 ^ 3 * 149273600 := by norm_num
  exact CFSG.Extraspecial.exists_normalizer_not_mem_of_mulEquiv e hx hy hzx hzy hcard
    (CFSG.Sporadic.He.fam_he_order.1.trans hn) (by norm_num) hhx hhy (by decide) S Q hS hQS hQ

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

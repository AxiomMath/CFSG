module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreSound
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.SporadicCarrierFinite
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsFp
import Certificates.Kernel.CoreGen.Glue
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreHeSevenData
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreHeThreeData

public section

namespace CFSG.AGLEmbeddingD2

open CFSG.SectionRank CFSG.Blueprint CFSG.AGLEmbedding.R3 CFSG.Open

theorem glbCore_He_three :
    ∀ S : Sylow 3 (NativeSporadic.Carrier .He),
      GLBCore 3 2 (S : Subgroup (NativeSporadic.Carrier .He)) = ⊤ := by
  intro S
  exact glbCore_two_eq_top_of_coreGenCheck (specP 7 50) (D := CoreHe3.spec)
    (by show Nat.Prime 3; norm_num) CertificateChecks.KernelCG.he3Core S

theorem glbCore_He_seven :
    ∀ S : Sylow 7 (NativeSporadic.Carrier .He),
      GLBCore 7 2 (S : Subgroup (NativeSporadic.Carrier .He)) = ⊤ := by
  intro S
  exact glbCore_two_eq_top_of_coreGenCheck (specP 7 50) (D := CoreHe7.spec)
    (by show Nat.Prime 7; norm_num)
    CertificateChecks.KernelCG.he7Core S

end CFSG.AGLEmbeddingD2

module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreSound
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2
import Certificates.Kernel.CoreGen.Glue
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreJ4ThreeData

public section

namespace CFSG.AGLEmbeddingD2

open CFSG.SectionRank CFSG.Blueprint CFSG.AGLEmbedding.R3 CFSG.Open

local instance finite_carrier_J4 : Finite (NativeSporadic.Carrier .J4) :=
  inferInstanceAs (Finite NativeSporadic.J4)

theorem glbCore_J4_three :
    ∀ S : Sylow 3 (NativeSporadic.Carrier .J4),
      GLBCore 3 2 (S : Subgroup (NativeSporadic.Carrier .J4)) = ⊤ := by
  intro S
  exact glbCore_two_eq_top_of_coreGenCheck (spec2 112) (D := CoreJ43.spec)
    (by show Nat.Prime 3; norm_num) CertificateChecks.KernelCG.j4Core S

end CFSG.AGLEmbeddingD2

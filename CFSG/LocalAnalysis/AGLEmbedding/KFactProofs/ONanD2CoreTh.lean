module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreSound
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2
import Certificates.Kernel.CoreGen.Glue
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2CoreThFiveData

public section

namespace CFSG.AGLEmbeddingD2

open CFSG.SectionRank CFSG.Blueprint CFSG.AGLEmbedding.R3 CFSG.Open

/-- The carrier of `Th` is finite, needed to state the theorem below. -/
local instance finite_carrier_Th : Finite (NativeSporadic.Carrier .Th) :=
  inferInstanceAs (Finite NativeSporadic.Th)

theorem glbCore_Th_five :
    ∀ S : Sylow 5 (NativeSporadic.Carrier .Th),
      GLBCore 5 2 (S : Subgroup (NativeSporadic.Carrier .Th)) = ⊤ := by
  intro S
  exact glbCore_two_eq_top_of_coreGenCheck (spec2 248) (D := CoreTh5.spec)
    (by show Nat.Prime 5; norm_num) CertificateChecks.KernelCG.thCore S

end CFSG.AGLEmbeddingD2

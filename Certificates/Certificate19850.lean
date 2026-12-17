
module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.HSOverDefs
import Certificates.Kernel.MaxD2.HSU35E.Glue

public section

namespace Certificates

open CertificateChecks

open CFSG.AGLEmbeddingD2 in
theorem certificate19850 : Nat.card hsOUA = 126000 ∧
    hsOUA ⊓ Subgroup.centralizer ({hsOT} : Set (Equiv.Perm (Fin 100))) = Subgroup.zpowers hsOT :=
  ⟨KernelMaxD2.HSU35E.hsU35E_card, KernelMaxD2.HSU35E.hsU35E_cent⟩

end Certificates

end

namespace CFSG.StandardType.SporadicShape
open CFSG
open CFSG.AGLEmbeddingD2
open CFSG.RankThree.Native

public theorem sporKRest_hsOR0_le_hs100P :
    hsOR0 ≤ hs100P :=
  hsOR0_le_UA.trans (hsOUA_le_UA2.trans hsOUA2_le)

end CFSG.StandardType.SporadicShape

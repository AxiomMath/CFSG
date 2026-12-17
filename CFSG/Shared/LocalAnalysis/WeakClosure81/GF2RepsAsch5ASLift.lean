module

public import CFSG.LocalAnalysis.WeakClosure81.GF2RepsAsch5ASDefs
import CFSG.LocalAnalysis.WeakClosure81.GF2RepsAsch5ASLift

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem exists_gammaSet_isE_not_le_of_inFSqAS {V H T M₀ : Subgroup G} {i j : ℕ}
    (hV : IsElemAbelian 2 V) (hT : IsSylowIn 2 T H) (hF : InFSqAS j H) (hTM : T ≤ M₀)
    (hHM : ¬ H ≤ M₀) (hA : ∃ A ∈ E3.gammaSet V i T, ¬ A ≤ pCoreOf 2 H) :
    ∃ A ∈ E3.gammaSet V i T, ∃ K : Subgroup G, E1.IsE j H T A K ∧ ¬ K ≤ M₀ := by
  obtain ⟨A₀, ⟨hA₀T, hA₀g⟩, hA₀O⟩ := hA
  obtain ⟨A, hAΩ, hAT, K, hK, hKM⟩ := exists_isE_not_le_of_inFSqAS hT hF hTM hHM
    (E3.isInvColl_gammaSet hV i H) ⟨A₀, ⟨hA₀T.trans hT.le, hA₀g⟩, hA₀O⟩
  exact ⟨A, ⟨hAT, hAΩ.2⟩, K, hK, hKM⟩

end CFSG.LocalAnalysis.WeakClosure81

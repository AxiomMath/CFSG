module

public import CFSG.Blueprint.Catalog
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel

namespace CFSG.LocalAnalysis.ComponentInitial.LinearCover
open Matrix
open LinearFlag

public theorem exists_mulEquiv_projectiveSL_of_lieModel {Q : Type} [Group Q] {n p f : ℕ}
    (h : CFSG.Blueprint.LieModel Q .PSL n p f) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
      Nonempty (Q ≃* projectiveSL n K) := by
  rcases h with ⟨-, hc⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
  · obtain ⟨-, K, hK, hfin, hcard, ⟨e⟩⟩ := hc
    exact ⟨K, hK, hfin, hcard, ⟨(e.trans
      (Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj n K).symm).trans
      (projectiveSpecialLinearEquivProjectiveSL n K)⟩⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)

end CFSG.LocalAnalysis.ComponentInitial.LinearCover

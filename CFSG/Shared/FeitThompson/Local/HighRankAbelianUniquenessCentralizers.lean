module

public import CFSG.FeitThompson.Statements.NonconjugateOutsideSigmaStatements
import CFSG.FeitThompson.Local.HighRankAbelianUniquenessCentralizers

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open Subgroup
open CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem exists_isPlaneAt_of_elementaryAbelianPRank_eq_two [Finite G] {p : ℕ} (hp : p.Prime)
    {X : Subgroup G} (h : elementaryAbelianPRank p ↥X = 2) :
    ∃ A ≤ X, Prep08.IsPlaneAt p A := by
  obtain ⟨A, hAX, hA⟩ :=
    exists_le_nonempty_mulEquiv_of_le_elementaryAbelianPRank (d := 2) hp h.ge
  exact ⟨A, hAX, isElementaryAbelian_of_nonempty_mulEquiv_multiplicative_pi hA,
    natCard_of_nonempty_mulEquiv_multiplicative_pi hA⟩

end CFSG.FeitThompson.Proofs

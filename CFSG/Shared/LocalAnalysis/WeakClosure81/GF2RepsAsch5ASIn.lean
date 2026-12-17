module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.Adapters.WholeGroupLayer
import CFSG.LocalAnalysis.WeakClosure81.GF2RepsAsch5ASIn

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (Fstar)

public theorem centralizer_eq_bot_of_fstar_top_eq {Q : Type} [Group Q] [Finite Q] {L : Subgroup Q}
    (hF : Fstar (⊤ : Subgroup Q) = L) (hsimple : IsSimpleGroup ↥L)
    (hnab : ∃ a b : ↥L, a * b ≠ b * a) : Subgroup.centralizer (L : Set Q) = ⊥ := by
  rw [fstar_top_eq_generalizedFitting] at hF
  subst hF
  exact CFSG.Adapters.centralizer_generalizedFitting_eq_bot_of_isSimpleGroup Q hsimple hnab

end CFSG.LocalAnalysis.WeakClosure81

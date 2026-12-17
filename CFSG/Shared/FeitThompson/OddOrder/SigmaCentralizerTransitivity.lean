module

public import CFSG.FeitThompson.Statements.NonconjugateOutsideSigmaStatements
import CFSG.FeitThompson.OddOrder.SigmaCentralizerTransitivity

namespace CFSG.FeitThompson.Proofs
open Subgroup
open CFSG.FeitThompson
open CFSG.FeitThompson
open CFSG.FeitThompson.Prep08
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem isCoatom_conjSubgroup {M : Subgroup G} (hM : IsCoatom M) (g : G) :
    IsCoatom (conjSubgroup M g) := isCoatom_conj_smul hM g⁻¹

end CFSG.FeitThompson.Proofs

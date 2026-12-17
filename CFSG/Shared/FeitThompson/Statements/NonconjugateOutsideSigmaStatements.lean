module

public import CFSG.FeitThompson.Statements.NonconjugateOutsideSigmaStatements
import CFSG.FeitThompson.OddOrder.SigmaPrimesWellDefined

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open CFSG.FeitThompson.Prep08
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G] [Finite G] {N : Subgroup G}

public theorem sigmaPrimes_conjSubgroup (N : Subgroup G) (g : G) :
    sigmaPrimes (Prep08.conjSubgroup N g) = sigmaPrimes N := sigmaPrimes_conj_smul N g⁻¹

end CFSG.FeitThompson.Proofs

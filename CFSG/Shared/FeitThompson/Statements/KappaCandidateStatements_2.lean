module

public import CFSG.FeitThompson.Representations.NoInducedIrreducibleFixedOrbitOrder
public import CFSG.FeitThompson.Statements.KappaCandidateStatements
import CFSG.FeitThompson.OddOrder.SigmaPrimesWellDefined

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem isSemidirect_of_isInternalSemidirectProduct {X Y Z : Subgroup G}
    (h : FreeCore.IsInternalSemidirectProduct X Y Z) : Prep03.IsSemidirect X Y Z :=
  ⟨h.left_le, h.right_le, h.le_normalizer, h.sup_eq, h.inf_eq_bot⟩

end CFSG.FeitThompson.Proofs

namespace CFSG.FeitThompson.Prep03
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G] {c : G}

public theorem sigmaPrimes_conjSub [Finite G] (M : Subgroup G) (c : G) :
    sigmaPrimes (conjSub M c) = sigmaPrimes M :=
  sigmaPrimes_conj_smul M c⁻¹

end CFSG.FeitThompson.Prep03

module

public import CFSG.FeitThompson.Statements.TauThirteenTypeIStatements
public import CFSG.FeitThompson.Statements.TypeIIIIVExclusionStatements

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open Subgroup
open CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
universe u
variable {G : Type u} [Group G]

public theorem derSignalizer_eq_dadeT [Finite G] (M : Subgroup G) :
    Prep05.derSignalizer M = Prep06.dadeT M := by
  funext a
  have hd : Prep05.derSignalizer M
      = Prep05.signalizerOn (((⁅M, M⁆ : Subgroup G) : Set G) \ {1}) := rfl
  by_cases ha : a ∈ ((⁅M, M⁆ : Subgroup G) : Set G) \ {1}
  · rw [hd, Prep05.signalizerOn_of_mem ha, Prep06.dadeT_of_mem ha,
      Prep05.signalizer_eq, Prep06.sigSignalizer_eq]
    rfl
  · rw [hd, Prep05.signalizerOn_of_notMem ha, Prep06.dadeT_of_notMem ha]

end CFSG.FeitThompson.Proofs

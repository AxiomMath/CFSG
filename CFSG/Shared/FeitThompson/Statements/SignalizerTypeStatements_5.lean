module

public import CFSG.FeitThompson.Statements.SignalizerTypeStatements
import CFSG.FeitThompson.OddOrder.SigmaPrimesWellDefined

namespace CFSG.FeitThompson
open Subgroup
open _root_.CFSG.FeitThompson
open _root_.CFSG.FeitThompson.Prep09
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G] [Finite G] {M : Subgroup G}

public theorem sigmaPrimes_conjSub (g : G) (M : Subgroup G) :
    sigmaPrimes (conjSub g M) = sigmaPrimes M :=
  sigmaPrimes_eq_of_coe_eq_conj_image (by rw [coe_conjSub, conjSet_def])

end CFSG.FeitThompson

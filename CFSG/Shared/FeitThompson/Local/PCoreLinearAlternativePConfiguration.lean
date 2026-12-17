module

public import CFSG.FeitThompson.Statements.TauThirteenTypeIStatements
import CFSG.FeitThompson.Local.PCoreLinearAlternativePConfiguration
import CFSG.FeitThompson.Representations.FixedPointFreeComplementOrderBounds

namespace CFSG.FeitThompson.PairedSupportingInnerNorm
open Subgroup
open CFSG.FeitThompson.Prep05
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem natCard_dvd_natCard_sub_one_of_free [Finite G] {A B : Subgroup G}
    (hnorm : B ≤ normalizer (A : Set G)) (hfree : IsFixedPointFreeOn A B) :
    Nat.card ↥B ∣ Nat.card ↥A - 1 :=
  card_dvd_card_sub_one_of_fixedPointFree (φ := conjOnNormalized A hnorm)
    fun b hb => CFSG.FeitThompson.Proofs.fixedPointFree_conjOnNormalized hnorm hfree b.2
      fun h => hb (Subtype.ext h)

end CFSG.FeitThompson.PairedSupportingInnerNorm

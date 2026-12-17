module

public import CFSG.ClassicalInvolution.Q3.Q3T6DSwap
public import CFSG.ClassicalInvolution.Q3.Q3T6DHexMain
import CFSG.ClassicalInvolution.Asc77.AscT3CLate8AEng
import CFSG.Shared.ClassicalInvolution.Q3.Q3T6DHexMain

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.Q3T6D

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Asc77.T3
  CFSG.ClassicalInvolution.Asc77.T3CII CFSG.ClassicalInvolution.Disconnected
  CFSG.ClassicalInvolution.Disconnected.AschTight
open scoped commutatorElement

section Std

variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}
  {K K' J : Subgroup G} {S : Sylow 2 G} {R R' W V : Subgroup G} {z t : G}

theorem Std20Three.late_inv_W (d : Std20Three K K' J S R R' W V z t) :
    ∀ w ∈ W, w * w = 1 → w = 1 ∨ w = z ∨ w = t ∨ w = z * t := by
  exact d.late_toG.late_inv_W

end Std

end CFSG.ClassicalInvolution.Q3.Q3T6D

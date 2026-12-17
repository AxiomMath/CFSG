module

public import CFSG.ClassicalInvolution.Q3.Q3T6DHexMain
import CFSG.ClassicalInvolution.Asc77.AscT3CLate9AEng
import CFSG.ClassicalInvolution.Q3.Q3T6DSwap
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

theorem Std20Three.late_W_le_N_K (d : Std20Three K K' J S R R' W V z t) :
    W ≤ Subgroup.normalizer (K : Set G) := by
  exact d.late_toG.late_W_le_N_K

theorem Std20Three.late_W_le_N_K' (d : Std20Three K K' J S R R' W V z t) :
    W ≤ Subgroup.normalizer (K' : Set G) := by
  exact d.late_toG.late_W_le_N_K'

theorem Std20Three.late_V_le_N_RR' (d : Std20Three K K' J S R R' W V z t) :
    V ≤ Subgroup.normalizer ((R ⊔ R' : Subgroup G) : Set G) := by
  exact d.late_toG.late_V_le_N_RR'

theorem Std20Three.late_SX (d : Std20Three K K' J S R R' W V z t) (c3 : Concl20_3 K K' V z) :
    (S : Subgroup G) ⊓ sec20X (CoreAssembly.conjClass K) z K K' = R ⊔ R' ⊔ V := by
  exact d.late_toG.late_SX c3

end Std

end CFSG.ClassicalInvolution.Q3.Q3T6D

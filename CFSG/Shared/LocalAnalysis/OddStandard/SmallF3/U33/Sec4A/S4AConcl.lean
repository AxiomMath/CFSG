module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4A.S4AConcl
import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.WreathB

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public lemma _root_.CFSG.OddStandard.SmallF3.HarrisU33.S4B.p0_fourGrp_le_baseGrp (hc : Ctx4 t L S x₁ x₂ lam rho tau) :
    fourGrp x₁ x₂ ≤ baseGrp x₁ x₂ := by
  rw [(hc.wreath.fourGrp_eq_omega).1]
  refine (Subgroup.closure_le (K := baseGrp x₁ x₂)).mpr ?_
  intro a ha
  exact ha.1

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

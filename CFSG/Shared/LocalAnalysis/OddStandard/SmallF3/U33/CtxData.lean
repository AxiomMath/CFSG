module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4A.S4AConcl
import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.CtxData

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G}

public lemma zpowers_t_le_W (hc : Ctx4 t L S x₁ x₂ lam rho tau) :
    Subgroup.zpowers t ≤ ctxW t x₁ x₂ := by
  rw [ctxW, ← hc.l43]
  exact le_sup_left

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

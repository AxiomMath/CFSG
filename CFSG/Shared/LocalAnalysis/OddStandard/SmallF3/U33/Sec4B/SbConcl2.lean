module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4B.SbConcl2
import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4B.SbQab

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {x₁ : G} {x₂ : G} {lam : G} {rho : G} {tau : G} {om : G}

public lemma Yq_elemAbelian (hc : Ctx13 t L S x₁ x₂ lam rho tau om) :
    CFSG.Open.IsElemAbelian 2 (ctxYq t tau x₁ x₂ rho) := by
  have hcomm : ∀ a ∈ ctxYq t tau x₁ x₂ rho, ∀ b ∈ ctxYq t tau x₁ x₂ rho, a * b = b * a :=
    fun a ha b hb => IsZ4Z4E4.comm hc.q_iso (ctxYq_le_ctxQ ha) (ctxYq_le_ctxQ hb)
  refine ⟨IsMulCommutative.of_comm (fun a b => Subtype.ext (hcomm a a.2 b b.2)), ?_⟩
  intro a ha
  exact ((mem_ctxYq_iff hc.q_iso a).mp ha).2

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

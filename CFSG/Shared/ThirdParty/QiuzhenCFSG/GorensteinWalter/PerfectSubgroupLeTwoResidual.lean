module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PerfectSubgroupLeTwoResidual

namespace CFSG.ComponentClassification.TBLit.L34FU
open CFSG
open CFSG
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem mem_twoResidualOf_top [IsSimpleGroup X] (hnab : ∃ a b : X, a * b ≠ b * a) (a : X) :
    a ∈ GorensteinWalter.twoResidualOf (⊤ : Subgroup X) := by
  have hcomm : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = (⊤ : Subgroup X) := by
    rcases (Subgroup.commutator_normal (⊤ : Subgroup X) ⊤).eq_bot_or_eq_top with h | h
    · exfalso
      obtain ⟨x, y, hxy⟩ := hnab
      apply hxy
      have h1 : ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ :=
        Subgroup.commutator_mem_commutator (mem_top x) (mem_top y)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
      exact h1
    · exact h
  have hperf : Group.IsPerfect ↥(⊤ : Subgroup X) := Subgroup.isPerfect_iff.mpr hcomm
  exact GorensteinWalter.perfect_subgroup_le_twoResidualOf ⊤ ⊤ le_rfl hperf (mem_top a)

end CFSG.ComponentClassification.TBLit.L34FU

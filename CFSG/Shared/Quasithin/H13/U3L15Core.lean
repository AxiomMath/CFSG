module

public import CFSG.Quasithin.H13.A6Inputs13_3
import CFSG.Quasithin.Background.F1Models
import CFSG.Quasithin.H13.U3L15Core

namespace CFSG.Quasithin.H13.U3
open Subgroup
open CFSG.Open
open CFSG.Quasithin
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

public theorem pCoreOf_le_o2Z (L : Subgroup G) : pCoreOf 2 L ≤ A6.o2Z L := by
  intro x hx
  have hxL : x ∈ L := LieType.BorelTits.pCoreOf_le 2 L hx
  have h1 : (⟨x, hxL⟩ : ↥L) ∈ CFSG.pCore 2 ↥L := coe_mem_pCoreOf_iff.1 hx
  refine ⟨⟨x, hxL⟩, ?_, rfl⟩
  show QuotientGroup.mk' (CFSG.pCore 2 ↥L) ⟨x, hxL⟩ ∈ Subgroup.center _
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 h1]
  exact Subgroup.one_mem _

end CFSG.Quasithin.H13.U3

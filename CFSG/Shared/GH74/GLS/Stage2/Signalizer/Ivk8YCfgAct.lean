module

public import Mathlib.GroupTheory.IsPerfect
import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8YCfgAct

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S3
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mem_centralizer_of_comm_central {J : Subgroup G} [Group.IsPerfect ↥J] {g : G}
    (hg : g ∈ normalizer (J : Set G))
    (h : ∀ j ∈ J, ∀ k ∈ J, k * (g * j * g⁻¹ * j⁻¹) = (g * j * g⁻¹ * j⁻¹) * k) :
    g ∈ centralizer (J : Set G) := by
  have h1 : YCfg.yAct J ⟨g, hg⟩ = 1 := by
    ext x
    obtain ⟨j, rfl⟩ := QuotientGroup.mk'_surjective (center ↥J) x
    show (YCfg.yAct J ⟨g, hg⟩) (QuotientGroup.mk j) = QuotientGroup.mk j
    rw [YCfg.yAct_apply_mk]
    show QuotientGroup.mk _ = QuotientGroup.mk j
    rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_center_iff]
    intro k
    apply Subtype.ext
    have := h (j : G) j.2 (k : G) k.2
    simp only [div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    exact this
  exact (YCfg.yAct_eq_one_iff J ⟨g, hg⟩).mp h1

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S3

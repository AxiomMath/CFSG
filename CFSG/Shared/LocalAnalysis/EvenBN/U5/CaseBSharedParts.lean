module

public import CFSG.LocalAnalysis.EvenBN.U5.CaseBSharedParts
import CFSG.LocalAnalysis.EvenBN.U5.Sec3EThree

namespace CFSG.LocalAnalysis.EvenBN.U5.Data
open Subgroup
open CFSG.Open
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.Blueprint
open scoped MatrixGroups commutatorElement
variable {G : Type} [Group G] [Finite G] {f : ℕ} {K : Type} [Field K] {h : UnitaryFieldData 2 f K} {d : Data G h}

public theorem sec38b_E_inf_N₂ (hp : d.CaseHyp) : d.E ⊓ d.N₂ = ⊥ := by
  have hq : CFSG.Open.IsQuasisimple ↥d.N₂ :=
    (hp.hyp.quasisimple_lieModel_N₂ (X := ↥d.N₂) ⟨MulEquiv.refl _⟩).1
  set Y : Subgroup ↥d.N₂ := (d.E ⊓ d.N₂).subgroupOf d.N₂ with hY
  have hYn : Y.Normal := ⟨fun y hy n => by
    rw [hY, mem_subgroupOf] at hy ⊢
    refine ⟨?_, ?_⟩
    · have := (mem_normalizer_iff.1 (d.N₂_le_normalizer_E n.2) y).1 hy.1
      simpa using this
    · exact (n * y * n⁻¹).2⟩
  have hYp : IsPGroup 2 Y :=
    ((hp.hyp.isPGroup_E hp.gms).to_le (inf_le_left : d.E ⊓ d.N₂ ≤ d.E)).of_equiv
      (subgroupOfEquivOfLe (inf_le_right : d.E ⊓ d.N₂ ≤ d.N₂)).symm
  have hY1 := sec38b_normal_two_group_eq_bot hq (sec38b_center_N₂ d) Y hYp
  refine eq_bot_iff.2 fun x hx => ?_
  have hxY : (⟨x, hx.2⟩ : ↥d.N₂) ∈ Y := mem_subgroupOf.2 hx
  rw [hY1, mem_bot] at hxY
  exact congrArg Subtype.val hxY

end CFSG.LocalAnalysis.EvenBN.U5.Data

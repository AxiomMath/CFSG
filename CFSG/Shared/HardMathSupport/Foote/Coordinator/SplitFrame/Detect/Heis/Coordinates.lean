module

public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Coordinates
public import CFSG.LieType.Chevalley.CoordinateFieldBaseChange

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
set_option linter.unusedSectionVars false
variable {τ : Tag} {K : Type} {L : Type} [Field K] [Field L]

public theorem coord_baseChange (f : K →+* L) {q : ModGL τ K} (hq : q ∈ Qθ τ K) :
    baseChangeGL f q ∈ Qθ τ L ∧
      heisCoord τ L (baseChangeGL f q) = fun β => f (heisCoord τ K q β) := by
  refine IrredF4Aux.Aux5.Qθ_ind (P := fun x => baseChangeGL f x ∈ Qθ τ L ∧
      heisCoord τ L (baseChangeGL f x) = fun β => f (heisCoord τ K x β)) ?_ ?_ ?_ ?_ ?_ q hq
  · refine ⟨by rw [map_one]; exact one_mem _, ?_⟩
    rw [map_one, heisCoord_one, heisCoord_one]
    funext β
    simp
  · rintro x y hx hy ⟨hxQ, hxc⟩ ⟨hyQ, hyc⟩
    refine ⟨by rw [map_mul]; exact mul_mem hxQ hyQ, ?_⟩
    rw [map_mul, (heisCoord_spec τ L).mul _ hxQ _ hyQ, (heisCoord_spec τ K).mul _ hx _ hy, hxc,
      hyc]
    funext β
    simp only [Pi.add_apply, map_add]
  · rintro x hx ⟨hxQ, hxc⟩
    refine ⟨by rw [map_inv]; exact inv_mem hxQ, ?_⟩
    rw [map_inv, heisCoord_inv hxQ, heisCoord_inv hx, hxc]
    funext β
    simp only [Pi.neg_apply, map_neg]
  · intro β hβ t
    rw [baseChangeGL_pinnedX]
    refine ⟨pinnedX_mem_Qθ_of_Deg1 hβ _, ?_⟩
    rw [(heisCoord_spec τ L).pinnedX_deg1 β hβ, (heisCoord_spec τ K).pinnedX_deg1 β hβ]
    funext γ
    by_cases h : γ = β
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  · intro t
    rw [baseChangeGL_pinnedX]
    refine ⟨IrredF4Aux.Aux5.Xθ_mem _, ?_⟩
    rw [(heisCoord_spec τ L).pinnedX_highRoot, (heisCoord_spec τ K).pinnedX_highRoot]
    funext γ
    simp

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux

module

public import CFSG.LocalAnalysis.QuasithinUnique.CatalogBridgeLinear
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.EvenSporadicStandard.M12Std.PropA

open Subgroup

theorem nonempty_alt5_of_quasisimple {H : Type*} [Group H] [Finite H]
    (hq : CFSG.IsQuasisimple H) (hc : ∀ h : H, (∀ h' : H, h * h' = h' * h) → h = 1)
    (h60 : Nat.card H = 60) : Nonempty (H ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨-, hsimple, -⟩ := hq
  have hcenter : Subgroup.center H = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    exact hc x fun y => (Subgroup.mem_center_iff.mp hx y).symm
  have ebot : H ⧸ Subgroup.center H ≃* H :=
    (QuotientGroup.quotientMulEquivOfEq hcenter).trans QuotientGroup.quotientBot
  have : IsSimpleGroup H :=
    @MulEquiv.isSimpleGroup H _ (H ⧸ Subgroup.center H) _ hsimple ebot.symm
  exact CFSG.QuasithinUnique.nonempty_mulEquiv_alternatingGroup_five_of_card_sixty h60

end CFSG.EvenSporadicStandard.M12Std.PropA

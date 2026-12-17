module

public import CFSG.Foundations.Basic
import CFSG.GroupTheory.LocalCores.Layer
import Mathlib.Order.CompletePartialOrder

namespace CFSG.GH74.GLS.Stage2.Local.P34
open Subgroup
open CFSG
variable {Y : Type} [Group Y] [Finite Y]

public theorem center_component_eq_bot (hF : fittingSubgroup Y = ⊥) {K : Subgroup Y} (hK : IsComponent K) :
    center ↥K = ⊥ := by
  have h1 := (CFSG.LocalCores.center_component_le_center_layer hK).trans (OddStandard.AltStdSec.center_layer_le_fitting (X := Y))
  rw [hF, le_bot_iff, Subgroup.map_eq_bot_iff] at h1
  rw [Subgroup.ker_subtype] at h1
  exact le_bot_iff.1 h1

end CFSG.GH74.GLS.Stage2.Local.P34

namespace CFSG.GH74.GLS.Stage2.Signalizer.L64

public theorem layer_quot_le {Y Q : Type*} [Group Y] [Group Q] (π : Y →* Q)
    (hπ : Function.Surjective π) : (layer Y).map π ≤ layer Q := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun K hK => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  by_cases hKf : K ≤ π.ker
  · rw [(Subgroup.map_eq_bot_iff K).mpr hKf]
    exact bot_le
  · exact CFSG.LocalCores.component_le_layer
      ⟨CFSG.LocalCores.isQuasisimple_map hK.1 π hKf, hK.2.map hπ⟩

end CFSG.GH74.GLS.Stage2.Signalizer.L64

namespace CFSG.EvenSporadicStandard.TwoHS.GH312
open Subgroup
open scoped Pointwise
variable {X : Type*} [Group X] [Finite X]

public theorem center_component_eq_bot' (hF : CFSG.fittingSubgroup X = ⊥) {K : Subgroup X}
    (hK : CFSG.IsComponent K) : Subgroup.center ↥K = ⊥ := by
  have h1 := (CFSG.LocalCores.center_component_le_center_layer hK).trans
    WholeGroup.center_layer_le_fittingSubgroup
  rw [hF, le_bot_iff, Subgroup.map_eq_bot_iff] at h1
  rw [Subgroup.ker_subtype] at h1
  exact le_bot_iff.1 h1

end CFSG.EvenSporadicStandard.TwoHS.GH312

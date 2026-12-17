module

public import CFSG.HardMathSupport.Cooperstein.Coordinator.Survivors.E7Rep
public import CFSG.LocalAnalysis.SeitzReduction.EPilotFusionEntrywise
import CFSG.LocalAnalysis.SeitzReduction.E8PilotLevi

namespace CFSG.GF2Type.SmithTypeE.E8
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.Minuscule
open CFSG.HardMathSupport.Cooperstein.Coordinator.Survivors
open CFSG.SeitzReduction
open CFSG.SeitzReduction.EPilot
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem e7Psi_pinnedElt {β : Fin (Tag.rank .E7) → ℤ} (hβ : IsRoot .E7 β) (c : K) :
    e7Psi K (pinnedElt .E7 β c) = e7Data_valid.xm K β c :=
  (e7Equiv (K := K)).symm_apply_eq.2
    (Subtype.ext (CFSG.SeitzReduction.E8Pilot.coe_e7Isogeny_xm hβ c).symm)

end CFSG.GF2Type.SmithTypeE.E8

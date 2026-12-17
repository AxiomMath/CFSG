module

public import CFSG.GH74.GLS.Classes
import CFSG.Adapters.StatedPSLTwoSeven

namespace CFSG.ComponentClassification.GS82PumpInputs.SporChev2
open CFSG
open Blueprint

public theorem inChev2_of_lieModel_psl_two_seven {X : Type} [Group X] (h : LieModel X .PSL 2 7 1) :
    GH74.GLS.InChev2 X := by
  have hc := Open.StatedAPI.statedClassicalModel_psl_three_two_of_psl_two_seven
    (GH74.Generic.BProg.B2.T4.T4OutCore.stated_PSL h)
  exact Or.inl ⟨.PSL, 3, 1, hc.1, Or.inl ⟨by decide, hc⟩⟩

end CFSG.ComponentClassification.GS82PumpInputs.SporChev2

module

public import CFSG.GH74.GLS.Classes
import CFSG.Adapters.StatedPSLTwoNine

namespace CFSG.ComponentClassification.GS82PumpInputs.SporChev2
open CFSG
open Blueprint

public theorem inChev2_of_lieModel_psl_two_nine {X : Type} [Group X] (h : LieModel X .PSL 2 3 2) :
    GH74.GLS.InChev2 X :=
  Or.inr (Or.inl h.nonempty_mulEquiv_alternating_six)

end CFSG.ComponentClassification.GS82PumpInputs.SporChev2

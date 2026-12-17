module

public import CFSG.GH74.GLS.Classes
import CFSG.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms

namespace CFSG.ComponentClassification.GS82PumpInputs.SporChev2
open CFSG
open Blueprint

public theorem inChev2_of_lieModel_psl_two_five {X : Type} [Group X]
    (h : LieModel X .PSL 2 5 1) : GH74.GLS.InChev2 X := by
  obtain ⟨e⟩ := QuasithinUnique.Setup.Family.alternating_five_of_model_five
    (GH74.Generic.BProg.B2.T4.T4OutCore.stated_PSL h)
  exact Or.inl ⟨.PSL, 2, 2, ⟨Nat.prime_two, by norm_num, le_rfl, by decide, by decide⟩,
    OddStandard.Seitz77.lieModel_of_alt e⟩

end CFSG.ComponentClassification.GS82PumpInputs.SporChev2

module

public import CFSG.LieType.Multipliers.U43Field
public import CFSG.LocalAnalysis.ComponentInitial.LinearUnitaryField

namespace CFSG.ComponentClassification.HarrisLit.P1.U43
open CFSG.LieType.Multipliers.U43
open CFSG.LocalAnalysis.ComponentInitial

public theorem unitaryFieldData : UnitaryFieldData 3 1 F9 :=
  ⟨Nat.prime_three, le_rfl, by rw [Nat.card_eq_fintype_card, F9.card_eq]; norm_num⟩

end CFSG.ComponentClassification.HarrisLit.P1.U43

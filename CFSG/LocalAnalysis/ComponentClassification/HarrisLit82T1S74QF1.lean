module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1S74F1
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1S74QDefs
import CFSG.Mathlib.Order.Hom.PowersetCard

public section

namespace CFSG.ComponentClassification.HarrisLit.T1.S74

open CFSG Subgroup CFSG.LieType.Universal.Spin

theorem f1Odd_holds : F1Odd := by
  intro K _ _ hodd
  rw [oddCoreOf_eq_radThree hodd (three_le_card_of_odd hodd)]
  exact ⟨card_radThree hodd, centralizer_le_sup hodd⟩

end CFSG.ComponentClassification.HarrisLit.T1.S74

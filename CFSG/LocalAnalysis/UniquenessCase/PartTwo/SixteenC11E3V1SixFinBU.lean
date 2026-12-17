module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11E3V1SixFinBT
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11E3V1SixFinBV1
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11E3V1SixFinBV2
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11E3V1SixFinBV3

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Quasithin.G6 Equiv

theorem sixVNat_act_tab {c : s1611e3_SixCode} (hc : s1611e3_sixCodeValid c)
    (u : SixE6 × SixE6) :
    s1611e3_sixVNat (s1611e3_sixGhatOf c u) = sixTabAct (sixCodeTab c) (s1611e3_sixVNat u) := by
  rw [s1611e3_sixVNat_act c u hc, sixCodeAct_eq_tab]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

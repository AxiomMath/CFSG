module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenB
import Certificates.Kernel.StdOdd.Cent7.C0
public import CFSG.Monster.Existence.StdOdd.Defs

public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

theorem c0Seven_of_certificate :
    C0Seven := by
  have h := KD.StdOdd.Cent7.c0Facts_K
  exact ⟨h.1, h.2⟩

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

module
public import CFSG.LieType.Multipliers.U43Kernel


public section

namespace CFSG.LieType.Multipliers.U43

open CFSG.CosetTable

theorem generate_twelve_three :
    ∀ x : ZMod 12 × ZMod 3, ∃ i < 3, ∃ j < 12, x = i • ((4, 0) : ZMod 12 × ZMod 3) + j • (9, 1) := by
  decide

end CFSG.LieType.Multipliers.U43

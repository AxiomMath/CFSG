module

public import Init.Data.Nat.Basic
public import Init.Data.Range.Basic
import Init.Data.Nat.Div.Basic

namespace CFSG.KC.Misc.Lines

public theorem legacyRange_size (n : Nat) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

end CFSG.KC.Misc.Lines

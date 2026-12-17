module

public import Certificates.Data.Kernel.SporSch.Co1RankCoord
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KS.SporSch.Co1Rank
open CFSG.KC.Co1RankCoord

public theorem mask_eq (n : ℕ) : mask n = 2 ^ n - 1 := by
  simp [mask, Nat.shiftLeft_eq]

end CFSG.KS.SporSch.Co1Rank

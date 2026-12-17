module

public import CFSG.Blueprint.MultiplierDefs
import CFSG.LieType.Steinberg.CentralExt.GriessClassical
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.RankThree.PartTwo.Sec15.ThmC

public theorem thmcm2_exceptional_psl {m : ℕ} (hm : 3 ≤ m) :
    CFSG.Blueprint.Multiplier.exceptionalOrders .PSL 3 2 m = (1, 1) := by
  rw [CFSG.LieType.Steinberg.CentralExt.GriessClassical.exceptionalOrders_PSL Nat.prime_two
    (by omega)]
  have h8 := eight_le_two_pow hm
  have hne2 : 2 ^ m ≠ 2 := by omega
  have hne4 : 2 ^ m ≠ 4 := by omega
  simp [CFSG.Open.griessPSLExceptional, hne2, hne4]

end CFSG.RankThree.PartTwo.Sec15.ThmC

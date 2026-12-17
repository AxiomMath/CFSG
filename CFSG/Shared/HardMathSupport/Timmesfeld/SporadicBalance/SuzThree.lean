module

public import CFSG.RankThree.Native.SuzFiveDefs
public import CFSG.Sporadic.SuzOddCore.Perms
import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.SuzThree
import CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier.Arith
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.RankThree.Native.SuzFiveCentralizers
import Certificates.Certificate36907

namespace CFSG.HardMathSupport.Solomon.Coordinator.YS08.SuzCopy
open CFSG.Monster.B.Co2
open CFSG.RankThree.Native
open CFSG.Monster.B.Fischer
open CFSG.Sporadic.SuzOddCore (suzM suzT suzEquivM suzM_le_suzT)

public theorem card_suzFiveQ_sylow :
    Nat.card (suzFiveQ.subgroupOf suzM) = 5 ^ (Nat.card suzM).factorization 5 := by
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe suzFiveQ_le_M).toEquiv, suzFiveQ_spec.2.1,
    factorization_card_suzM_five]
  norm_num

end CFSG.HardMathSupport.Solomon.Coordinator.YS08.SuzCopy

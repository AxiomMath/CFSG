module

public import CFSG.Sporadic.SuzOddCore.InvPerms
import CFSG.Sporadic.SuzOddCore.InvCentralizers

namespace CFSG.Sporadic.SuzRecog.C1Model
open Subgroup
open CFSG.Sporadic.SuzOddCore
set_option linter.unusedSectionVars false

public theorem invE_le_suzM : invE 1 ≤ suzM := by
  rw [invE_eq_centM (by norm_num)]
  exact inf_le_right

end CFSG.Sporadic.SuzRecog.C1Model

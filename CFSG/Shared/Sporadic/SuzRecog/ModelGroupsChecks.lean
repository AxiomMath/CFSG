module

public import CFSG.Sporadic.SuzOddCore.InvPerms
public import CFSG.Sporadic.SuzRecog.ModelGroupsChecks

namespace CFSG.Sporadic.SuzRecog.ModelGroups
open CFSG.Sporadic.SuzOddCore
open CFSG.Monster.B.Co2
open CFSG.Sporadic.SuzRecog.ModelGroupsCheck

public theorem rep_t1 : Rep 1782 t1A (suzInv 1) := rep_suzInv (by norm_num)

end CFSG.Sporadic.SuzRecog.ModelGroups

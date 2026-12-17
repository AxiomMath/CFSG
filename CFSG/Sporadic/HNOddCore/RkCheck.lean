module

public import CFSG.Sporadic.HNOddCore.RankData
public import CFSG.Sporadic.HNOddCore.InvData
public meta import CFSG.Sporadic.HNOddCore.RankData
public meta import CFSG.Sporadic.HNOddCore.InvData
public import CFSG.Sporadic.HNOddCore.RkCheckInputs

public section

namespace CFSG.Sporadic.HNOddCore.Native

open CFSG.Sporadic.He.Native CFSG.ONSchreier.Native CFSG.Sporadic.HNSchreier
open CFSG.Sporadic.HNSchreier.Native

@[expose] def invRanks : List Nat := [56, 64, 56]

end CFSG.Sporadic.HNOddCore.Native

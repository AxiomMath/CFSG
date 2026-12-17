module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.FFOrth3Aux1
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.FFOrth3Aux2

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V}

end CFSG.OddStandard.SmallF3.Omega

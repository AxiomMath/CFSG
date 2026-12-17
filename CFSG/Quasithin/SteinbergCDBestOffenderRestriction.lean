module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.OffenderBasic
public import CFSG.Assembly.Defs

public section

namespace CFSG.Quasithin.SteinbergCD

open CFSG Subgroup CFSG.QuasithinUnique.Setup.Offender
open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

section Groups

variable {G : Type*} [Group G]

end Groups

end SteinbergCD

open Subgroup SteinbergCD CFSG.QuasithinUnique.Setup.Offender

end CFSG.Quasithin

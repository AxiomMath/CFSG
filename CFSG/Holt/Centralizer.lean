module

public import CFSG.Open.FusionDefs

public section

namespace CFSG.Holt

open MulAction CFSG.Open

variable {X : Type*} [Group X] {Ω : Type*} [MulAction X Ω]

variable [Finite X] [Finite Ω] [IsPretransitive X Ω] {z : X}

end CFSG.Holt

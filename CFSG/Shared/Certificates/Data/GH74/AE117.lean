module

public import Certificates.Data.GH74.AE117
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.ClassicalInvolution.Q3.TL4.Mdl117
open Certificates.AE117
variable {n : ℕ}

public theorem indL_nil : indL ([] : List (Fin n)) = 0 := funext fun i => by simp [indL]

end CFSG.ClassicalInvolution.Q3.TL4.Mdl117

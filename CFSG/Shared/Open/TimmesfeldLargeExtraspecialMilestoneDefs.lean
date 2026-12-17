module

public import CFSG.Open.TimmesfeldLargeExtraspecialMilestoneDefs
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

namespace CFSG.LargeExtraspecial.S7
open Subgroup
open Module
open QuadraticMap
open CFSG.Open
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem timmesfeldIsometries_eq (Q : QuadraticForm (ZMod 2) V) :
    timmesfeldIsometries (Q : V → ZMod 2) = TauCeti.QuadraticMap.orthogonalGroup Q := by
  ext g
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  rfl

end CFSG.LargeExtraspecial.S7

module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
import CFSG.FeitThompson.Local.FrattiniArgumentNormalSylow

namespace CFSG.FeitThompson
open Pointwise
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {X : Type*} [Group X]

public theorem conj_smul_eq_of_subgroupOf {V S T : Subgroup X} (hS : S ≤ V) (hT : T ≤ V) {v : V}
    (h : MulAut.conj v • S.subgroupOf V = T.subgroupOf V) :
    MulAut.conj (v : X) • S = T := by
  have := congrArg (fun W : Subgroup V => W.map V.subtype) h
  simpa [map_subtype_conj_smul, Subgroup.map_subgroupOf_eq_of_le hS,
    Subgroup.map_subgroupOf_eq_of_le hT] using this

end CFSG.FeitThompson

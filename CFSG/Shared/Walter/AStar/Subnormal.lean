module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs
public import Mathlib.GroupTheory.IsSubnormal
import CFSG.Walter.AStar.Subnormal
import Mathlib.Order.CompletePartialOrder

namespace CFSG.ComponentClassification.HarrisLit
open CFSG
open Subgroup

public theorem pPrimeCore_eq_bot_of_isSubnormal {G : Type*} [Group G] [Finite G]
    (hG : pPrimeCore 2 G = ⊥) {J : Subgroup G} (hJ : J.IsSubnormal) : pPrimeCore 2 ↥J = ⊥ := by
  have h := Walter.map_pPrimeCore_le_of_isSubnormal hJ
  rw [hG, le_bot_iff, map_eq_bot_iff_of_injective _ J.subtype_injective] at h
  exact h

end CFSG.ComponentClassification.HarrisLit

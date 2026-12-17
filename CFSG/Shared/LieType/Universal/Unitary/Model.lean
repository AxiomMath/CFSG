module

public import CFSG.Open.StatedDefs
import CFSG.LieType.Universal.Unitary.Model
import CFSG.Open.StatedCenterThree

namespace CFSG.ASVolI
open CFSG.Open
open Subgroup

public theorem burnsideTA12_center_statedSU_eq {K : Type} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) :
    center ↥(StatedSU 3 q K) = (StatedScalars (Fin 3) K).subgroupOf (StatedSU 3 q K) :=
  le_antisymm (burnsideTA12_center_statedSU_le_scalars hK)
    (CFSG.LieType.Universal.Unitary.statedScalars_subgroupOf_le_center 3 q)

end CFSG.ASVolI

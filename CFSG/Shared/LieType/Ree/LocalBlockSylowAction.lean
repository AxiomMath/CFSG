module

public import CFSG.LieType.Ree.LocalBlockSylowAction
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

namespace CFSG.LieType.SeitzGeneration
open scoped Pointwise
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Ree
open CFSG.LieType.Ree.ReeTag
variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}

public theorem reeLocalParabolic_le_normalizer_complement (j : Fin F4.fixedOrbitCount) :
    F4.reeLocalParabolic K a j ≤
      Subgroup.normalizer (F4.reeFixedOrbitComplementUnipotent K a j : Set (ModGL F4.tag K)) :=
  fun _ hx => mem_normalizer_inf_of_mem
    (parabolicSubgroup_le_normalizer_parabolicRadical (F4.fixedOrbitSet j)
      (Subgroup.mem_inf.1 hx).2)
    (Subgroup.le_normalizer (Subgroup.mem_inf.1 hx).1)

end CFSG.LieType.SeitzGeneration

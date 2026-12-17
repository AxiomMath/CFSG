module

public import CFSG.Quasithin.EmptyFaithful.S153XLoc
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

namespace CFSG.Quasithin.X1469.Asm
open CFSG.Quasithin
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem esub_le_blockU {K Iz : Subgroup G}
    (hN : K ≤ Subgroup.normalizer ((blockU K : Subgroup G) : Set G)) : Esub K Iz ≤ blockU K :=
  Subgroup.commutator_le.mpr fun _ hu _ hk => comm_mem_of_mem hu (hN (Subgroup.mem_inf.mp hk).1)

end CFSG.Quasithin.X1469.Asm

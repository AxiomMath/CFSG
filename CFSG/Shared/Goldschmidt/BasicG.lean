module

public import CFSG.Goldschmidt.BasicG
import CFSG.Mathlib.GroupTheory.Commutator.Basic

namespace CFSG.Goldschmidt.G55
open CFSG.GorensteinWalter
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem fstarZero_le (H : Subgroup G) : fstarZero H ≤ generalizedFittingSubgroupOf H :=
  sup_le ((sd_commutator_self_le _).trans le_sup_left) inf_le_left

end CFSG.Goldschmidt.G55

module

public import CFSG.Quasithin.Vol2.GoldschmidtF431G2ModelPar
public import CFSG.Quasithin.Vol2.GoldschmidtF431G2Root

namespace CFSG.Quasithin.H13.F431.G2.NFLie
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [CharP K 2]

public theorem U_le_Pmin (i : Fin Tag.G2.rank) : U K ≤ Pmin K i := fun _ hx =>
  Subgroup.mem_subgroupOf.2 (borelGroup_le_parabolicSubgroup _
    (Subgroup.mem_sup_right (mem_U_iff.1 hx)))

end CFSG.Quasithin.H13.F431.G2.NFLie

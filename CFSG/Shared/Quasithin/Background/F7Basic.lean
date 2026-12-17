module

public import CFSG.Quasithin.Background.A1cTransfer
public import CFSG.Quasithin.Background.F7Basic

namespace CFSG.Quasithin.H13.S126L26
open CFSG.Quasithin
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjSubgroup_eq (V : Subgroup G) (g : G) : conjSubgroup V g = conjSub g⁻¹ V := by
  ext x
  rw [mem_conjSubgroup_iff, mem_conjSub, inv_inv]

end CFSG.Quasithin.H13.S126L26

namespace CFSG.Quasithin.Vol2.Ch11.SecG
variable {G : Type} [Group G]

public theorem conjSub_eq_conjSubgroup (g : G) (X : Subgroup G) : conjSub g X = conjSubgroup X g⁻¹ := by
  ext x
  rw [mem_conjSub, mem_conjSubgroup_iff, inv_inv]

end CFSG.Quasithin.Vol2.Ch11.SecG

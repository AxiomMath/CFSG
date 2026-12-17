module

public import CFSG.Quasithin.Background.A1cTransfer
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.Quasithin.Vol2.Ch11.SecB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem map_conj_eq_conjSubgroup (U : Subgroup G) (h : G) :
    U.map (MulAut.conj h).toMonoidHom = conjSubgroup U h⁻¹ := by
  ext x
  rw [mem_conj_map, mem_conjSubgroup_iff, inv_inv]

end CFSG.Quasithin.Vol2.Ch11.SecB

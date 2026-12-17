module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core
import Mathlib.Order.CompletePartialOrder

namespace CFSG.Quasithin.SzQ

public theorem eq_bot_of_isPGroup_two_of_le_fitting {G : Type*} [Group G] [Finite G]
    (hcore : CFSG.pCore 2 G = ⊥) {D : Subgroup G} (hD : IsPGroup 2 D)
    (hDF : D ≤ CFSG.fittingSubgroup G) : D = ⊥ := by
  have hDF' : IsPGroup 2 (D.subgroupOf (CFSG.fittingSubgroup G)) :=
    hD.of_equiv (Subgroup.subgroupOfEquivOfLe hDF).symm
  obtain ⟨P, hP⟩ := hDF'.exists_le_sylow
  have hPcore : P.map (CFSG.fittingSubgroup G).subtype ≤ CFSG.pCore 2 G :=
    Sylow.map_le_pCore inferInstance inferInstance 2 P
  rw [hcore, le_bot_iff] at hPcore
  rw [eq_bot_iff, ← Subgroup.map_subgroupOf_eq_of_le hDF]
  exact (Subgroup.map_mono hP).trans hPcore.le

end CFSG.Quasithin.SzQ

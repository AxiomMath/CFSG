module

public import CFSG.GH74.QTGen4.DSGen4.Leaf.L34ParabB
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherFieldFourFixed
public import CFSG.Quasithin.Vol2.GoldschmidtF431SpBorel
public import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_2BorelL3
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.GH74.QTGen4.DSGen4.L34

open CFSG.Quasithin.H13.F431.L3.P3
open CFSG.QuasithinUnique.Fin257.L3
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped Pointwise

theorem card_projUnitriangular_four {F : Type} [Field F] [Finite F] (hq : Nat.card F = 4) :
    Nat.card (projUnitriangular 3 F) = 64 := by
  rw [card_projUnitriangular_three hq]
  norm_num

theorem card_normalizer_U {F : Type} [Field F] [Finite F] [CharP F 2] (hq : Nat.card F = 4) :
    Nat.card ↥(Subgroup.normalizer ((projUnitriangular 3 F : Subgroup (projectiveSL 3 F)) :
      Set (projectiveSL 3 F))) = 192 := by
  have hsup := stepA_card_sup (projUnitriangular 3 F) (torus3 F)
    torus3_le_normalizer projUnitriangular_inf_torus3
  rw [normalizer_U_eq_sup_torus3, hsup, card_projUnitriangular_four hq, card_torus3 hq]

theorem normalizer_U_eq_inf_V {F : Type} [Field F] [Finite F] [CharP F 2] :
    Subgroup.normalizer ((projUnitriangular 3 F : Subgroup (projectiveSL 3 F)) :
        Set (projectiveSL 3 F)) =
      Subgroup.normalizer ((CFSG.QuasithinUnique.Fin257.L3.V2 : Subgroup (projectiveSL 3 F)) :
        Set (projectiveSL 3 F)) ⊓
      Subgroup.normalizer ((CFSG.QuasithinUnique.Fin257.L3.V1 : Subgroup (projectiveSL 3 F)) :
        Set (projectiveSL 3 F)) := by
  rw [inf_comm]
  exact (CFSG.QuasithinUnique.Borel252.BorelData.inf_norm
    CFSG.QuasithinUnique.Borel252.L3.borelData_L3).symm

theorem card_normalizer_inf_V {F : Type} [Field F] [Finite F] [CharP F 2] (hq : Nat.card F = 4) :
    Nat.card ↥(Subgroup.normalizer ((CFSG.QuasithinUnique.Fin257.L3.V2 :
        Subgroup (projectiveSL 3 F)) : Set (projectiveSL 3 F)) ⊓
      Subgroup.normalizer ((CFSG.QuasithinUnique.Fin257.L3.V1 :
        Subgroup (projectiveSL 3 F)) : Set (projectiveSL 3 F))) = 192 := by
  rw [← normalizer_U_eq_inf_V]
  exact card_normalizer_U hq

end CFSG.GH74.QTGen4.DSGen4.L34

end

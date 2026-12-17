module

public import CFSG.Blueprint.Catalog
import CFSG.ClassicalInvolution.Orders.Classical

namespace CFSG.OddStandard.SmallF3
open CFSG.Blueprint
open CFSG.Open

public theorem card_lieModel_PSp_2_3 {Q : Type} [Group Q] (h : LieModel Q .PSp 2 3 1) :
    Nat.card Q = 25920 := by
  have hc := (CFSG.ClassicalInvolution.card_statedClassicalModel_of_ne_two (G := Q)
      (show (3 : ℕ) ≠ 2 by norm_num) (h.statedClassicalModel_of_ne_zero (by norm_num))).2.2.1 rfl
  rw [hc]
  decide +kernel

end CFSG.OddStandard.SmallF3

namespace CFSG.OddStandard.SmallF3
open CFSG.Blueprint
open CFSG.Open

public theorem card_lieModel_POmegaPlus_4_3 {Q : Type} [Group Q]
    (h : LieModel Q .POmegaPlus 4 3 1) : Nat.card Q = 4952179814400 := by
  have hc := (CFSG.ClassicalInvolution.card_statedClassicalModel_of_ne_two (G := Q)
      (show (3 : ℕ) ≠ 2 by norm_num) (h.statedClassicalModel_of_ne_zero (by norm_num))).2.2.2.2.1 rfl
  rw [hc]
  decide +kernel

end CFSG.OddStandard.SmallF3

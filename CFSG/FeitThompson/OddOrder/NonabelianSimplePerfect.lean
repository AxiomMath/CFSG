module
public import Mathlib.GroupTheory.IsPerfect
import CFSG.FeitThompson.Foundations.DerivedSubgroupCharacteristic
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic_2

public section

set_option autoImplicit true
set_option maxSynthPendingDepth 3

namespace CFSG.FeitThompson

variable {G : Type*} [Group G]

theorem closure_setOf_inv_mul_inv_mul_mul_eq_top_of_not_isMulCommutative [IsSimpleGroup G]
    (h : ¬ IsMulCommutative G) :
    Subgroup.closure {g : G | ∃ x y : G, x⁻¹ * y⁻¹ * x * y = g} = ⊤ := by
  rw [closure_setOf_inv_mul_inv_mul_mul_eq_commutator]
  exact LocalAnalysis.RankThreeUC.AGL81C.commutator_eq_top_of_simple h

theorem commutator_eq_top_of_oddOrder_of_proper_solvable [Finite G] [IsSimpleGroup G]
    (hna : ¬ IsMulCommutative G) (_hodd : Odd (Nat.card G))
    (_hsolv : ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H) :
    _root_.commutator G = ⊤ :=
  LocalAnalysis.RankThreeUC.AGL81C.commutator_eq_top_of_simple hna

end CFSG.FeitThompson

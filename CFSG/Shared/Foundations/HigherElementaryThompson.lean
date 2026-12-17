module

public import CFSG.Foundations.Basic
import CFSG.Foundations.HigherElementaryThompson
import Mathlib.Algebra.Order.Ring.Star

namespace CFSG.GH74.GLS.Th2Sig6
open Subgroup
variable {G : Type} [Group G]

public theorem two_pow_le_card [Finite G] {B : Subgroup G} (hB : CFSG.IsElementaryAbelian 2 ↥B) {n : ℕ}
    (hn : n ≤ CFSG.pRank 2 ↥B) : 2 ^ n ≤ Nat.card ↥B := by
  rw [C3.Layer1.Back.card_eq_two_pow_pRank hB]
  exact Nat.pow_le_pow_right (by norm_num) hn

end CFSG.GH74.GLS.Th2Sig6

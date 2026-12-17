module

public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

public section

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Proving

variable {G : Type*} [Group G]

theorem simple_odd_normal_eq_bot [IsSimpleGroup G] (N : Subgroup G) [N.Normal]
    (hnot : ¬ Odd (Nat.card G)) (hodd : Odd (Nat.card N)) : N = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h
  · exact h
  · rw [h, Subgroup.card_top] at hodd
    exact absurd hodd hnot

end CFSG.ClassicalInvolution.Q3.PhilipHall.Proving

end

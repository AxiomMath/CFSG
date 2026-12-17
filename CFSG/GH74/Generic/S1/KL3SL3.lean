module

public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
public import CFSG.Timmesfeld.Orders.ClassicalLinear
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

open Subgroup
open scoped MatrixGroups

namespace CFSG.GH74.Generic.S1

variable {F : Type} [Field F] [Finite F]

theorem kl3_isSimple_sl3 (hF3 : Nat.card F = 3) : IsSimpleGroup SL(3, F) := by
  have h := (CFSG.LinearGroups.linear_projective_simple (K := F) (n := 3) (by norm_num)
    (Or.inl le_rfl)).2.1
  exact ((QuotientGroup.quotientMulEquivOfEq (center_sl3_eq_bot hF3)).trans
    QuotientGroup.quotientBot).isSimpleGroup_congr.1 h

theorem kl3_nonabelian_sl3 (hF3 : Nat.card F = 3) : ∃ a b : SL(3, F), a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have htop : center SL(3, F) = ⊤ :=
    eq_top_iff.2 fun x _ => Subgroup.mem_center_iff.2 fun g => hcon g x
  rw [center_sl3_eq_bot hF3] at htop
  have hcard : Nat.card SL(3, F) = 1 := by
    rw [← Subgroup.card_top (G := SL(3, F)), ← htop, Subgroup.card_bot]
  rw [card_sl3_three hF3] at hcard
  omega

end CFSG.GH74.Generic.S1

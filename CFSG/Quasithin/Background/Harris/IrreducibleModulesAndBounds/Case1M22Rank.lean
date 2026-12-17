module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1M22
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.G11Defs

public section

namespace CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds

open CFSG.Quasithin CFSG.Quasithin.G11 CFSG.Blueprint

theorem m22_autRank :
    ∀ B : Subgroup (MulAut (NativeSporadic.Carrier .M22)),
      (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) → (∀ x ∈ B, x * x = 1) → Nat.card B ≤ 2 ^ 5 := by
  have : Finite (NativeSporadic.Carrier .M22) :=
    Nat.finite_of_card_ne_zero (by
      show Nat.card NativeSporadic.M22 ≠ 0
      rw [CFSG.Sporadic.Mathieu.card_M22]
      norm_num)
  exact autRank_of_outer_two H13.J4.center_M22
    CFSG.Sporadic.Schreier.m22_mulAut_card (r := 4) CFSG.QuasithinUnique.Setup.X1.m22_rank_le

end CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds

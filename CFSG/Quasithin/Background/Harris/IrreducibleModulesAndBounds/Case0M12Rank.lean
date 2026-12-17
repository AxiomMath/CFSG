module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1M12
public import CFSG.LocalAnalysis.SectionRank.SporadicCatalog
public import CFSG.Quasithin.Background.G11Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds

open CFSG.Quasithin CFSG.Quasithin.G11 CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms

theorem m12_autRank :
    ∀ B : Subgroup (MulAut ↥NativeSporadic.M12),
      (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) → (∀ x ∈ B, x * x = 1) → Nat.card B ≤ 2 ^ 4 :=
  fun B hc hs => autRank_of_outer_two (S := ↥NativeSporadic.M12)
    CFSG.Sporadic.Schreier.m12_center_eq_bot'
    CFSG.Sporadic.Schreier.m12_mulAut_card (r := 3) CFSG.QuasithinUnique.Setup.X1.m12_rank_le B hc hs

theorem m12_cover :
    ∀ (_E : Type) [Group _E] [Finite _E] [Group.IsPerfect _E] (π : _E →* NativeSporadic.Carrier .M12),
      Function.Surjective π → π.ker ≤ Subgroup.center _E → Odd (Nat.card π.ker) → π.ker = ⊥ :=
  fun _E _ _ _ π hπ hC hodd => CFSG.SectionRank.M12_perfect_odd_cover_trivial π hπ hC hodd

end CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds

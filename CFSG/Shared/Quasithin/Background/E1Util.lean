module

public import CFSG.Quasithin.Background.B6Defs
import CFSG.Quasithin.Background.A3ComponentsBasic

namespace CFSG.Quasithin.C126.Nat

public theorem twoResidual_eq_of_perfect {Γ : Type*} [Group Γ] [Finite Γ] {L : Subgroup Γ}
    (hL : ⁅L, L⁆ = L) : twoResidual L = L := by
  obtain ⟨T, hT, -⟩ := Loc442Q.exists_sylowTwo_ge (bot_le : (⊥ : Subgroup Γ) ≤ L) IsPGroup.of_bot
  have h1 : perfectCore L ≤ twoResidual L :=
    perfectCore_le_of_sup_solvable (twoResidual_le L)
      ((Subgroup.normal_subgroupOf_iff_le_normalizer (twoResidual_le L)).2
        (le_normalizer_twoResidual L))
      (by rw [sup_comm]; exact (sup_twoResidual_eq hT).symm)
      (H13.S126T2.isSolvable_of_isPGroup hT.2.1)
  rw [perfectCore_eq_self_of_perfect hL] at h1
  exact le_antisymm (twoResidual_le L) h1

end CFSG.Quasithin.C126.Nat

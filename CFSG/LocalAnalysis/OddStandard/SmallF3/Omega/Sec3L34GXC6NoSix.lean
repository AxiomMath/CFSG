module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3L34GXC6Def
import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.RankThree.PartTwo.Census.OddClassical.LinearTwo
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.OddStandard.SmallF3.Omega

open CFSG.Blueprint
open scoped MatrixGroups

theorem l34g_c6_of_lieModel_psl2_char3 {Y : Type} [Group Y] {f : ℕ}
    (hY : LieModel Y .PSL 2 3 f) : L34GC6 Y := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := hY.statedClassicalModel_of_ne_zero (by norm_num)
  let φ : Y ≃* PSL(2, K) :=
    e.trans (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 K).symm
  have : CharP K 3 := charP_three_of_card hK
  intro σ _ y u hy hu hyu _ _
  exfalso
  refine CFSG.RankThree.PartTwo.Census.not_commute_PSL_two_char_three (φ u) (φ y) ?_ ?_ ?_
  · rw [MulEquiv.orderOf_eq]
    exact hu
  · rw [MulEquiv.orderOf_eq]
    exact hy
  · rw [← map_mul, ← map_mul, hyu]

end CFSG.OddStandard.SmallF3.Omega

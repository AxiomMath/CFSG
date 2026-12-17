module

public import CFSG.RankThree.PartTwo.Sec13.Item13Inputs
public import CFSG.Sporadic.Mathieu.M12
public import CFSG.Sporadic.Mathieu.M22
public import CFSG.Sporadic.J2
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.RankThree.PartTwo.KFacts.KS14

open CFSG CFSG.Blueprint
open scoped commutatorElement

section Simple

variable {G : Type*} [Group G]

theorem isPerfect_center_of_isSimpleGroup [Finite G] [IsSimpleGroup G]
    (h : ¬ (Nat.card G).Prime) : Group.IsPerfect G ∧ Subgroup.center G = ⊥ :=
  ⟨Sporadic.Fi24I301Cover.isPerfect_of_isSimpleGroup (Sec4.Census.Karpilovsky.UniversalCoverMonster.PointSig.exists_noncomm_of_card h),
    GorensteinWalter.Helpers.center_eq_bot_of_noncommutative (Sec4.Census.Karpilovsky.UniversalCoverMonster.PointSig.exists_noncomm_of_card h)⟩

end Simple

theorem sporadicModels131 : Sec13.SporadicModels131 := by
  obtain ⟨-, -, h22⟩ := CFSG.Sporadic.Mathieu.fam_m22_simplicity
  obtain ⟨-, -, h12⟩ := CFSG.Sporadic.Mathieu.fam_m12_simplicity
  have hJ := CFSG.Sporadic.J2.isSimpleGroup_J2
  refine ⟨isPerfect_center_of_isSimpleGroup ?_, isPerfect_center_of_isSimpleGroup ?_,
    isPerfect_center_of_isSimpleGroup ?_⟩
  · rw [CFSG.Sporadic.Mathieu.card_M22]
    norm_num
  · rw [CFSG.Sporadic.Mathieu.card_M12]
    norm_num
  · rw [CFSG.Sporadic.J2.card_J2]
    norm_num

end CFSG.RankThree.PartTwo.KFacts.KS14

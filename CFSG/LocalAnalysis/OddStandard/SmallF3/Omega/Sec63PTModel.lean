module

public import CFSG.RankThree.PartOne.AUTSL.Interface
public import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel
public import CFSG.LocalAnalysis.EvenSmallLie.SympSix.Child3SelL39Out
public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6Defs
import CFSG.Shared.LocalAnalysis.ComponentInitial.LinearCoverModel_2

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

theorem sec63PT_exists_equiv_p3 {G : Type} [Group G] {Y : Subgroup G} (h : IsOmega6Plus Y) :
    Nonempty (↥Y ⧸ oddCore ↥Y ≃*
      CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 4 (ZMod 3)) := by
  unfold IsOmega6Plus at h
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ :=
    CFSG.LocalAnalysis.ComponentInitial.LinearCover.exists_mulEquiv_projectiveSL_of_lieModel h
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = Fintype.card (ZMod 3) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hK]
    norm_num
  exact ⟨e.trans (CFSG.EvenSmallLie.Child3.SelL39.projectiveSLCongr
    (FiniteField.ringEquivOfCardEq hc))⟩

theorem sec63PT_nontrivial_p3 :
    Nontrivial (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 4 (ZMod 3)) := by
  have hsimple : IsSimpleGroup
      (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 4 (ZMod 3)) := by
    have := (CFSG.LinearGroups.linear_projective_simple (K := ZMod 3) (n := 4) (by norm_num)
      (Or.inl (by norm_num))).2.1
    exact (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL
      4 (ZMod 3)).symm.isSimpleGroup
  exact hsimple.toNontrivial

end CFSG.OddStandard.SmallF3.Omega

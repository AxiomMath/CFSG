module

public import CFSG.LocalAnalysis.ComponentClassification.FiveCatC5ExcBasic
public import CFSG.LocalAnalysis.ComponentClassification.FiveCatTwoLayerC5Basic

namespace CFSG.ComponentClassification.SolMax.FiveCat.TwoL5.Exc1
open CFSG
open Subgroup

public theorem noLitLayer_of_noLitA5 {G : Type} [Group G] (h : C5Exc.NoLitA5 G) : NoLitLayer G := by
  rintro L ⟨hL, hA, hz⟩
  obtain ⟨z, hzc, hz2⟩ := h L hL hA
  have hzz : z * z = 1 := by
    rw [← sq, ← hz2]
    exact pow_orderOf_eq_one z
  have h1 : (z : G) = 1 :=
    hz z z.2 (fun y hy => (congrArg Subtype.val (mem_center_iff.mp hzc ⟨y, hy⟩)).symm)
      (congrArg Subtype.val hzz)
  have h2 : z = 1 := Subtype.ext h1
  rw [h2, orderOf_one] at hz2
  exact absurd hz2 (by norm_num)

end CFSG.ComponentClassification.SolMax.FiveCat.TwoL5.Exc1

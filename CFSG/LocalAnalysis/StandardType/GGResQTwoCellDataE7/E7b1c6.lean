module

public import CFSG.LocalAnalysis.StandardType.GGResIDisp.E7
public import CFSG.LocalAnalysis.StandardType.GGResQTwoCellData
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.StandardType.GGResQTwoCellDataE7

open CFSG.StandardType
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def w_E7b1c6_0_0 : GGResQTwoCell 7 :=
  .reuse ((GGResIShape.E7b1c6.cell3.getD 0 (0, 0, .o2b)).2.2)

@[expose] def w_E7b1c6_0_1 : GGResQTwoCell 7 :=
  .reuse ((GGResIShape.E7b1c6.cell3.getD 1 (0, 0, .o2b)).2.2)

@[expose] def w_E7b1c6_0_2 : GGResQTwoCell 7 :=
  .reuse ((GGResIShape.E7b1c6.cell3.getD 2 (0, 0, .o2b)).2.2)

@[expose] def w_E7b1c6_1_0 : GGResQTwoCell 7 :=
  .reuse ((GGResIShape.E7b1c6.cell3.getD 3 (0, 0, .o2b)).2.2)

@[expose] def w_E7b1c6_1_1 : GGResQTwoCell 7 :=
  .commonKernel [2, 1, 1, 0, 1, 2, 0, 1]

@[expose] def w_E7b1c6_1_2 : GGResQTwoCell 7 :=
  .reuse ((GGResIShape.E7b1c6.cell3.getD 5 (0, 0, .o2b)).2.2)

@[expose] def w_E7b1c6_2_0 : GGResQTwoCell 7 :=
  .reuse ((GGResIShape.E7b1c6.cell3.getD 6 (0, 0, .o2b)).2.2)

@[expose] def w_E7b1c6_2_1 : GGResQTwoCell 7 :=
  .reuse ((GGResIShape.E7b1c6.cell3.getD 7 (0, 0, .o2b)).2.2)

@[expose] def w_E7b1c6_2_2 : GGResQTwoCell 7 :=
  .commonKernel [0, 2, 0, 0, 1, 2, 0, 1]

theorem hcell_E7b1c6_0_0 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (0 : ZMod 3) (0 : ZMod 3) (w_E7b1c6_0_0) = true := by
  rw [show w_E7b1c6_0_0 = .reuse ((GGResIShape.E7b1c6.cell3.getD 0 (0, 0, .o2b)).2.2) from rfl]
  refine ggResQTwoCellCheck_reuse_of_cellCheck ?_ ?_
  · decide
  · have h := GGResIShape.E7b1c6.hcell3 (0 : ZMod 3) (0 : ZMod 3)
    have hfind : GGResIShape.E7b1c6.cell3.find?
        (fun w => w.1 == (0 : ZMod 3).val && w.2.1 == (0 : ZMod 3).val) =
        some ((0 : ZMod 3).val, (0 : ZMod 3).val,
          ((GGResIShape.E7b1c6.cell3.getD 0 (0, 0, .o2b)).2.2)) := by rfl
    rw [ggCellAtI, hfind] at h
    exact h

theorem hcell_E7b1c6_0_1 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (0 : ZMod 3) (1 : ZMod 3) (w_E7b1c6_0_1) = true := by
  rw [show w_E7b1c6_0_1 = .reuse ((GGResIShape.E7b1c6.cell3.getD 1 (0, 0, .o2b)).2.2) from rfl]
  refine ggResQTwoCellCheck_reuse_of_cellCheck ?_ ?_
  · decide
  · have h := GGResIShape.E7b1c6.hcell3 (0 : ZMod 3) (1 : ZMod 3)
    have hfind : GGResIShape.E7b1c6.cell3.find?
        (fun w => w.1 == (0 : ZMod 3).val && w.2.1 == (1 : ZMod 3).val) =
        some ((0 : ZMod 3).val, (1 : ZMod 3).val,
          ((GGResIShape.E7b1c6.cell3.getD 1 (0, 0, .o2b)).2.2)) := by rfl
    rw [ggCellAtI, hfind] at h
    exact h

theorem hcell_E7b1c6_0_2 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (0 : ZMod 3) (2 : ZMod 3) (w_E7b1c6_0_2) = true := by
  rw [show w_E7b1c6_0_2 = .reuse ((GGResIShape.E7b1c6.cell3.getD 2 (0, 0, .o2b)).2.2) from rfl]
  refine ggResQTwoCellCheck_reuse_of_cellCheck ?_ ?_
  · decide
  · have h := GGResIShape.E7b1c6.hcell3 (0 : ZMod 3) (2 : ZMod 3)
    have hfind : GGResIShape.E7b1c6.cell3.find?
        (fun w => w.1 == (0 : ZMod 3).val && w.2.1 == (2 : ZMod 3).val) =
        some ((0 : ZMod 3).val, (2 : ZMod 3).val,
          ((GGResIShape.E7b1c6.cell3.getD 2 (0, 0, .o2b)).2.2)) := by rfl
    rw [ggCellAtI, hfind] at h
    exact h

theorem hcell_E7b1c6_1_0 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (1 : ZMod 3) (0 : ZMod 3) (w_E7b1c6_1_0) = true := by
  rw [show w_E7b1c6_1_0 = .reuse ((GGResIShape.E7b1c6.cell3.getD 3 (0, 0, .o2b)).2.2) from rfl]
  refine ggResQTwoCellCheck_reuse_of_cellCheck ?_ ?_
  · decide
  · have h := GGResIShape.E7b1c6.hcell3 (1 : ZMod 3) (0 : ZMod 3)
    have hfind : GGResIShape.E7b1c6.cell3.find?
        (fun w => w.1 == (1 : ZMod 3).val && w.2.1 == (0 : ZMod 3).val) =
        some ((1 : ZMod 3).val, (0 : ZMod 3).val,
          ((GGResIShape.E7b1c6.cell3.getD 3 (0, 0, .o2b)).2.2)) := by rfl
    rw [ggCellAtI, hfind] at h
    exact h

theorem hcell_E7b1c6_1_1 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (1 : ZMod 3) (1 : ZMod 3) (w_E7b1c6_1_1) = true := by
  rw [show w_E7b1c6_1_1 = .commonKernel [2, 1, 1, 0, 1, 2, 0, 1] from rfl]
  exact ggResQTwoCellCheckK_imp (.commonKernel [2, 1, 1, 0, 1, 2, 0, 1]) (by decide +kernel)

theorem hcell_E7b1c6_1_2 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (1 : ZMod 3) (2 : ZMod 3) (w_E7b1c6_1_2) = true := by
  rw [show w_E7b1c6_1_2 = .reuse ((GGResIShape.E7b1c6.cell3.getD 5 (0, 0, .o2b)).2.2) from rfl]
  refine ggResQTwoCellCheck_reuse_of_cellCheck ?_ ?_
  · decide
  · have h := GGResIShape.E7b1c6.hcell3 (1 : ZMod 3) (2 : ZMod 3)
    have hfind : GGResIShape.E7b1c6.cell3.find?
        (fun w => w.1 == (1 : ZMod 3).val && w.2.1 == (2 : ZMod 3).val) =
        some ((1 : ZMod 3).val, (2 : ZMod 3).val,
          ((GGResIShape.E7b1c6.cell3.getD 5 (0, 0, .o2b)).2.2)) := by rfl
    rw [ggCellAtI, hfind] at h
    exact h

theorem hcell_E7b1c6_2_0 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (2 : ZMod 3) (0 : ZMod 3) (w_E7b1c6_2_0) = true := by
  rw [show w_E7b1c6_2_0 = .reuse ((GGResIShape.E7b1c6.cell3.getD 6 (0, 0, .o2b)).2.2) from rfl]
  refine ggResQTwoCellCheck_reuse_of_cellCheck ?_ ?_
  · decide
  · have h := GGResIShape.E7b1c6.hcell3 (2 : ZMod 3) (0 : ZMod 3)
    have hfind : GGResIShape.E7b1c6.cell3.find?
        (fun w => w.1 == (2 : ZMod 3).val && w.2.1 == (0 : ZMod 3).val) =
        some ((2 : ZMod 3).val, (0 : ZMod 3).val,
          ((GGResIShape.E7b1c6.cell3.getD 6 (0, 0, .o2b)).2.2)) := by rfl
    rw [ggCellAtI, hfind] at h
    exact h

theorem hcell_E7b1c6_2_1 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (2 : ZMod 3) (1 : ZMod 3) (w_E7b1c6_2_1) = true := by
  rw [show w_E7b1c6_2_1 = .reuse ((GGResIShape.E7b1c6.cell3.getD 7 (0, 0, .o2b)).2.2) from rfl]
  refine ggResQTwoCellCheck_reuse_of_cellCheck ?_ ?_
  · decide
  · have h := GGResIShape.E7b1c6.hcell3 (2 : ZMod 3) (1 : ZMod 3)
    have hfind : GGResIShape.E7b1c6.cell3.find?
        (fun w => w.1 == (2 : ZMod 3).val && w.2.1 == (1 : ZMod 3).val) =
        some ((2 : ZMod 3).val, (1 : ZMod 3).val,
          ((GGResIShape.E7b1c6.cell3.getD 7 (0, 0, .o2b)).2.2)) := by rfl
    rw [ggCellAtI, hfind] at h
    exact h

theorem hcell_E7b1c6_2_2 :
    ggResQTwoCellCheck (CartanMatrix.E 7) 1 6 (-1) (-1) (2 : ZMod 3) (2 : ZMod 3) (w_E7b1c6_2_2) = true := by
  rw [show w_E7b1c6_2_2 = .commonKernel [0, 2, 0, 0, 1, 2, 0, 1] from rfl]
  exact ggResQTwoCellCheckK_imp (.commonKernel [0, 2, 0, 0, 1, 2, 0, 1]) (by decide +kernel)

@[expose] def wits_E7b1c6 : List (ℕ × ℕ × GGResQTwoCell 7) :=
  [(0, 0, w_E7b1c6_0_0), (0, 1, w_E7b1c6_0_1), (0, 2, w_E7b1c6_0_2), (1, 0, w_E7b1c6_1_0), (1, 1, w_E7b1c6_1_1), (1, 2, w_E7b1c6_1_2), (2, 0, w_E7b1c6_2_0), (2, 1, w_E7b1c6_2_1), (2, 2, w_E7b1c6_2_2)]

theorem hwits_E7b1c6 :
    GGResQTwoCellCheckAll (CartanMatrix.E 7) 1 6 (-1) (-1) wits_E7b1c6 := by
  intro u v
  rcases RankThree.PartTwo.Sec21.FF79.S3.zmod3_cases u with rfl | rfl | rfl
  · rcases RankThree.PartTwo.Sec21.FF79.S3.zmod3_cases v with rfl | rfl | rfl
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_0_0) (by rfl)]
      exact hcell_E7b1c6_0_0
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_0_1) (by rfl)]
      exact hcell_E7b1c6_0_1
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_0_2) (by rfl)]
      exact hcell_E7b1c6_0_2
  · rcases RankThree.PartTwo.Sec21.FF79.S3.zmod3_cases v with rfl | rfl | rfl
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_1_0) (by rfl)]
      exact hcell_E7b1c6_1_0
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_1_1) (by rfl)]
      exact hcell_E7b1c6_1_1
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_1_2) (by rfl)]
      exact hcell_E7b1c6_1_2
  · rcases RankThree.PartTwo.Sec21.FF79.S3.zmod3_cases v with rfl | rfl | rfl
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_2_0) (by rfl)]
      exact hcell_E7b1c6_2_0
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_2_1) (by rfl)]
      exact hcell_E7b1c6_2_1
    · rw [ggResQTwoCellAt_of_find (w := w_E7b1c6_2_2) (by rfl)]
      exact hcell_E7b1c6_2_2

end CFSG.StandardType.GGResQTwoCellDataE7

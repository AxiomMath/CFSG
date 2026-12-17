module

public import CFSG.Open.PGLModelDefs
import CFSG.RankThree.PartTwo.Census.Classical.EvenUnitary
import CFSG.RankThree.PartTwo.Sec4.Item413Orders

namespace CFSG.RankThree.PartTwo.Sec21
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.Assembly.RankThreeEven (projSL projSU projSp)
open CFSG.Assembly (IsElemAbelian)

public theorem not_twentySeven_dvd_card_projSU_five_four : ¬ 27 ∣ Nat.card (projSU 5 2 2) := by
  have hU := Sec4.unitaryFieldData_galoisField 2 2 (by norm_num)
  have hSU := CFSG.RankThree.PartTwo.Census.card_statedSU_five_four hU
  have : Finite (CFSG.Assembly.LowTwoRank.StatedSU 5 (2 ^ 2) (GaloisField 2 (2 * 2))) :=
    Nat.finite_of_card_ne_zero (by rw [hSU]; norm_num)
  intro h
  have h1 := h.trans (Sec4.card_projSU_dvd 5 2 2)
  rw [hSU] at h1
  norm_num at h1

end CFSG.RankThree.PartTwo.Sec21

module

public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.RankThree.PartOne.KF.ClsBasic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian

public section

namespace CFSG.LocalAnalysis.RankThreeUC

theorem localRank_le_two_of_no_cube {X : Type} [Group X] [Finite X] {r : ℕ} (hr : r.Prime)
    (h : ∀ E : Subgroup X, (∀ x ∈ E, x ^ r = 1) → Nat.card E = r ^ 3 → False) :
    CFSG.Assembly.RankThreeEven.localRank r X ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ CFSG.Assembly.RankThreeEven.localRank r X := by omega
  obtain ⟨U, -, -, E, -, hE, hcard⟩ :=
    CFSG.RankThree.PartOne.exists_elemAbelian_of_le_localRank hr (k := 3) (by norm_num) h3
  exact h E (fun x hx => CFSG.elemPow_eq_one_of_isElementaryAbelian x hx) hcard

end CFSG.LocalAnalysis.RankThreeUC

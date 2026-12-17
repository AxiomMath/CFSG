module

public import CFSG.GH74.QTGen4.Perfect.ActsTrivially
public import CFSG.GH74.QTGen4.Perfect.Quasisimple
public import CFSG.Foundations.Basic
import CFSG.Shared.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs

public section

namespace CFSG.GH74.QTGen4

theorem actsTriviallyStmt_holds : ActsTriviallyStmt :=
  fun hperf hQ hR φ => eq_one_of_perfect_of_card_dvd_20160 hperf hQ hR φ

theorem isQuasisimple_of_perfect_card_dvd_20160 {Q : Type} [Group Q] [Finite Q] [Nontrivial Q]
    (hperf : commutator Q = ⊤) (hO2 : CFSG.pCore 2 Q = ⊥)
    (hsol : ∀ N : Subgroup Q, N.Normal → N ≠ ⊤ → Group.IsSolvable ↥N)
    (hcard : Nat.card Q ∣ 20160) : CFSG.IsQuasisimple Q :=
  Quasithin.H13.isQuasisimple_of_gw
    (isQuasisimple_of_perfect_of_card_dvd_20160 actsTriviallyStmt_holds hperf hO2 hsol hcard)

end CFSG.GH74.QTGen4

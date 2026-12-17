module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Fourteen1
import CFSG.Mathlib.Data.Nat.Prime.Defs

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem s16h_pRank_le_one_of_isL3 {X : Type} [Group X] [Finite X]
    {H : Subgroup X} {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h : IsL3 ↥H 1) :
    CFSG.Open.pRank q H ≤ 1 := by
  by_contra hlt
  have hr : 2 ≤ CFSG.Open.pRank q H := by omega
  exact not_sq_dvd_168 hq hq2
    (card_eq_of_isL3 h ▸ s16h_sq_dvd_card_of_two_le_pRank hq hr)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

module

public import CFSG.Quasithin.Background.A1bPGroups
public import CFSG.Quasithin.Background.D2Basic
import CFSG.Quasithin.Background.B1Coprime

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public lemma s16e_e9_fixV_eq_bot [Finite W] (hW : ∀ w : W, w ^ 2 = 1)
    {L : Subgroup (MulAut W)} (hL : IsElemAbelianOfRank 3 2 ↥L)
    (hWL : commSub ⊤ L = ⊤) : fixV L = ⊥ := by
  have hodd : Odd (Nat.card L) := by
    rw [s16e_d5_card_L hL]
    norm_num
  have h := EmptyFaithfulMultiple.L15412.fixV_inf_commSub_eq_bot hW hodd (Y := L)
  rw [hWL, inf_top_eq] at h
  exact h

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

module

public import CFSG.LocalAnalysis.RankThreeUC.K37HGKit
public import CFSG.LocalAnalysis.GLTheoremB.PiGenSeven
public import CFSG.LocalAnalysis.RankThreeUC.K37HDefs
import CFSG.Shared.LocalAnalysis.RankThreeUC.AGL81S15K37Split

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K37H

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC.S15.K37

theorem k37Rest₉_holds : K37Rest₉ := by
  intro X _ _ K E S hs hO
  exfalso
  obtain ⟨-, -, ⟨e⟩⟩ := hO
  have : Group.IsPerfect ↥K := hs.quasi.1
  obtain ⟨k, hk⟩ := (K37Setting.isPGroup_center hs).exists_card_eq
  have hodd : Odd (Nat.card (Subgroup.center ↥K)) := by
    rw [hk]
    exact Odd.pow (by decide : Odd 3)
  exact k37G_false_of_le_centGenI hs
    (CFSG.LocalAnalysis.GLTheoremB.le_centGenI_of_seven (K37Setting.le_normalizer_K hs) hs.elem hodd e)

end CFSG.LocalAnalysis.RankThreeUC.S15.K37H

end

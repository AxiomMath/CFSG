module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.K1419ExcMain
public import CFSG.LocalAnalysis.GLTheoremA.CatA.K1419ExcOrdBasic
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.LocalAnalysis.GLTheoremA.K1419E

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.HardMathSupport.Solomon.Coordinator.I1420 (lieOrderFormula)

theorem l3u3Ord_orderTits : ¬ 7 ∣ orderTits ∧ orderTits ≤ 366157135872 := by
  unfold orderTits
  constructor <;> norm_num

section Bridge


theorem l3u3Ord_card_ambiguous_le {S : Type} [Group S] [Finite S]
    (h : catalogIs S (ambiguousChev 2)) : Nat.card S ≤ 20160 := by
  obtain ⟨i, hi, ⟨e⟩⟩ := h
  cases i with
  | cyclic p hp => exact hi.elim
  | sporadic n => exact hi.elim
  | alternating n hn =>
    refine fld_card_alt_le ?_ e
    simp only [ambiguousChev] at hi
    omega
  | lie dl =>
    obtain ⟨d, hv⟩ := dl
    have hcard := CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds ⟨d, hv⟩ S ⟨e⟩
    cases d with
    | A r q =>
      rcases r with _ | _ | r
      · exact hi.elim
      · have hq : q.card = 7 := by
          simp only [ambiguousChev] at hi
          omega
        rw [hcard]
        simp only [lieOrderFormula, hq]
        decide +kernel
      · exact hi.elim
    | twistedA r q =>
      rcases r with _ | _ | _ | r
      · exact hi.elim
      · exact hi.elim
      · have hq : q.card = 3 := by
          simp only [ambiguousChev] at hi
          omega
        rw [hcard]
        simp only [lieOrderFormula, hq]
        decide +kernel
      · rcases r with _ | r
        · exact absurd hi.2 (by norm_num)
        · exact hi.elim
    | _ => exact hi.elim

theorem excOrderRes_holds (hF : L3U3Facts) : ExcOrderRes := by
  intro S _ _ _ _ hS β
  rcases hS with hamb | ⟨⟨d, hv⟩, hd, ⟨e⟩⟩
  · exact not_l3u3Pumpup_of_card_le hF β (l3u3Ord_card_ambiguous_le hamb)
  · have hcard := CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds ⟨d, hv⟩ S ⟨e⟩
    cases d with
    | suzuki m =>
      refine not_l3u3Pumpup_of_not_three_dvd hF β ?_
      rw [hcard]
      exact GLTheoremB.MovingAround.Claims1110m.not_three_dvd_orderSuzuki_d4cls m
    | tits =>
      obtain ⟨h7, hle⟩ := l3u3Ord_orderTits
      exact not_l3u3Pumpup_of_not_seven_dvd hF β (by rw [hcard]; exact h7)
        (by rw [hcard]; exact hle)
    | _ => rcases hd with hd | hd <;> exact hd.elim

end Bridge

end CFSG.LocalAnalysis.GLTheoremA.K1419E

end

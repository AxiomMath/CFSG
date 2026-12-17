module

public import CFSG.LocalAnalysis.ComponentInitial.LocalComponents
public import CFSG.Quasithin.Vol2.Ch11SecE42A36
public import CFSG.Quasithin.Vol2.Ch1ModO2

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecE

open CFSG.Open CFSG.Blueprint CFSG.Quasithin.H13

variable {G : Type} [Group G] [Finite G]

theorem not_isQuasisimple_of_case21 {H Kp : Subgroup G} (hKp : Kp ∈ cComp H)
    (h21 : ⁅(CFSG.oddCore ↥(modO2Image H Kp)).map (modO2Image H Kp).subtype,
      modO2Image H Kp⁆ ≠ ⊥) :
    ¬ CFSG.IsQuasisimple (↥Kp ⧸ CFSG.pCore 2 ↥Kp) := by
  intro hQ
  obtain ⟨e⟩ := modO2_mulEquiv hKp
  have hQ' := (CFSG.LocalAnalysis.ComponentInitial.isQuasisimple_congr e).1 hQ
  have hne : CFSG.oddCore ↥(modO2Image H Kp) ≠ ⊤ := by
    intro htop
    have hodd : Odd (Nat.card ↥(modO2Image H Kp)) := by
      rw [← Subgroup.card_top, ← htop]
      exact OddStandard.SmallF3.Omega.ff_odd_card_oddCore _
    exact GH74.GLS.Stage1.Main.g2_not_solvable_of_quasisimple hQ' (CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd)
  have hZ := RankThree.PartTwo.Sec14.Proof1413Res2.le_center_of_isQuasisimple' hQ' hne
  apply h21
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  rintro _ ⟨x, hx, rfl⟩
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have := Subgroup.mem_center_iff.mp (hZ hx) ⟨y, hy⟩
  simpa using congrArg Subtype.val this

end CFSG.Quasithin.Vol2.Ch11.SecE

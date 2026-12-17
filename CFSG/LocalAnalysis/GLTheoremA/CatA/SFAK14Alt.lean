module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.K14ChevFacts
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4


theorem K14NotAlt_holds : K14NotAlt := by
  intro S _ m hm hcat ⟨e⟩
  have : Finite S := Finite.of_equiv (alternatingGroup (Fin m)) e.toEquiv.symm
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hc : Nat.card S = Nat.factorial m / 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
  have hS : Nat.card S = 13685760 ∨ Nat.card S = 1451520 := by
    rcases hcat with h | h
    · exact Or.inl (K14Spor.card_u5two h)
    · exact Or.inr (K14Spor.card_sp6two h)
  rcases Nat.lt_or_ge m 12 with h12 | h12
  · interval_cases m <;> norm_num [Nat.factorial] at hc <;> omega
  · have h12' : Nat.factorial 12 ≤ Nat.factorial m := Nat.factorial_le h12
    norm_num [Nat.factorial] at h12'
    omega

end CFSG.LocalAnalysis.GLTheoremA

end

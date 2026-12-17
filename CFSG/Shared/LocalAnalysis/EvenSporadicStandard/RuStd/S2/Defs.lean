module

public import CFSG.LocalAnalysis.EvenSporadicStandard.RuStd.S2.Defs
import CFSG.ClassicalGroups.Unitary.Simple

namespace CFSG.EvenSporadicStandard.RuStd.S2.Close

public theorem u43_simple : IsSimpleGroup U43 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := CFSG.ClassicalGroups.Unitary.isSimpleGroup_statedProj_statedSU
    (CFSG.LieType.Multipliers.U43.F9) 3 1
    (by rw [Nat.card_eq_fintype_card, CFSG.LieType.Multipliers.U43.F9.card_eq]; norm_num) 4
    (by norm_num) (by simp)
  rw [pow_one] at h
  exact h

end CFSG.EvenSporadicStandard.RuStd.S2.Close

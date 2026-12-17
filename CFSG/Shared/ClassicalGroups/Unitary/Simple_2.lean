module

public import CFSG.LieType.Multipliers.U43Action
import CFSG.ClassicalGroups.Unitary.Simple

namespace CFSG.EvenSporadicStandard.TwoFi22.DS81
open CFSG.LieType.Multipliers
open CFSG.LieType.Multipliers.U43

public theorem isSimpleGroup_X₀ : IsSimpleGroup X₀ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := CFSG.ClassicalGroups.Unitary.isSimpleGroup_statedProj_statedSU F9 3 1
    (by rw [Nat.card_eq_fintype_card, F9.card_eq]; norm_num) 4 (by norm_num) (by decide)
  rwa [pow_one] at h

end CFSG.EvenSporadicStandard.TwoFi22.DS81

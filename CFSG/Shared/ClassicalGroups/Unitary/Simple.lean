module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.LieType.Multipliers.U43Action
import CFSG.ClassicalGroups.Unitary.Simple

namespace CFSG.ComponentClassification.CatFC

public theorem psu_isSimpleGroup_X₀ : IsSimpleGroup CFSG.LieType.Multipliers.U43.X₀ := by
  have h := CFSG.ClassicalGroups.Unitary.isSimpleGroup_statedProj_statedSU
    CFSG.LieType.Multipliers.U43.F9 3 1
    (by rw [Nat.card_eq_fintype_card, CFSG.LieType.Multipliers.U43.F9.card_eq]; norm_num) 4
    (by norm_num) (by simp)
  rwa [pow_one] at h

end CFSG.ComponentClassification.CatFC

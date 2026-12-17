module

public import CFSG.Fischer.Classification.Unitary.Model
import CFSG.Assembly.GL83LieDefs
import CFSG.ClassicalGroups.Symplectic.Simple
import CFSG.GH74.Exceptional.UnitaryFourTwo

namespace CFSG.Quasithin.SimsF5

public theorem isSimpleGroup_U2_four : IsSimpleGroup (CFSG.Fischer.Classification.Unitary.U2 4) := by
  have : IsSimpleGroup CFSG.GH74.Exceptional.PSp43 :=
    CFSG.ClassicalGroups.Symplectic.isSimpleGroup_statedProj_statedSp (ZMod 3) 2 (by norm_num)
      (Or.inr (Or.inl ⟨by rw [Nat.card_eq_fintype_card, ZMod.card], le_rfl⟩))
  exact CFSG.GH74.Exceptional.psp43EquivU2.symm.isSimpleGroup

end CFSG.Quasithin.SimsF5

module

public import CFSG.LocalAnalysis.StandardType.GGQTwoLMMod
import CFSG.LocalAnalysis.StandardType.GGQTwoLMModHmAuxQm

public section

namespace CFSG.StandardType.QTwo

open CFSG.StandardType CFSG.Blueprint CFSG.Open CFSG.StandardType.UCoord

theorem qTwoLMSkel_isQmModel_transposition {m : ℕ} {V : Type} [Group V]
    {ρ : Equiv.Perm (Fin m) →* MulAut V} (h : IsQmModel m V ρ) (a b : Fin m) (hab : a ≠ b) :
    ρ (Equiv.swap a b) ^ 2 = 1 ∧ Nat.card {v : V // ρ (Equiv.swap a b) v = v} * 3 = Nat.card V :=
  ⟨by rw [sq, ← map_mul, Equiv.swap_mul_self, map_one], qTwoLMH_fix_swap_card_qmodel h a b hab⟩

end CFSG.StandardType.QTwo

end

module

public import CFSG.Quasithin.Background.C2Blocks
import CFSG.LocalAnalysis.ComponentInitial.SymplecticFlagOrder
import CFSG.Quasithin.Background.B6Sections

namespace CFSG.Quasithin
open CFSG.Open
open CFSG.QuasithinUnique
open CFSG.Quasithin.Vol2.Ch10.SecA
variable {G : Type} [Group G] {L : Subgroup G}

public theorem card_quotPCore_of_isSp4Block (h : IsSp4Block L) : Nat.card (↥L ⧸ CFSG.pCore 2 ↥L) = 979200 := by
  obtain ⟨-, F, _, _, hF, α, hα, hk, -⟩ := h
  have : Finite F := inferInstance
  have hF' : Nat.card F = 2 ^ 2 := by rw [Nat.card_eq_fintype_card, hF]; norm_num
  rw [SmithC27.card_quot_eq_of_surj α hα hk, card_Sp4_pow hF']
  norm_num

end CFSG.Quasithin

module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.I1431ChevTwoDefs
import CFSG.LocalAnalysis.GLTheoremA.CatB.Bridges

namespace CFSG.LocalAnalysis.GLTheoremA.I1431C2

public theorem U42Pumpup.card_dvd {S : Type} [Group S] [Finite S] {α : MulAut S} (h : U42Pumpup S α) :
    25920 ∣ Nat.card S := by
  obtain ⟨-, -, J, -, hT⟩ := h
  rw [← CatB.U48.card_of_isU4two hT]
  exact (Subgroup.card_quotient_dvd_card _).trans
    ((Subgroup.card_quotient_dvd_card _).trans (Subgroup.card_subgroup_dvd_card J))

end CFSG.LocalAnalysis.GLTheoremA.I1431C2

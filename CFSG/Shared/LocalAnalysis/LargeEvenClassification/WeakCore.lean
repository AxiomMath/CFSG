module

public import CFSG.LocalAnalysis.LargeEvenClassification.WeakCore
public import CFSG.Open.GLADefs

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type*} [Group G]

public theorem glaWeakCore_eq_weakTwoGeneratedPCore [Finite G] (p : ℕ) (P : Subgroup G) :
    GLAWeakCore p P = CFSG.LargeEvenClassification.Helpers.weakTwoGeneratedPCore p P := by
  refine le_antisymm (sSup_le ?_) (iSup_le fun Q => le_sSup ⟨Q.1, Q.2.1, Q.2.2.1, Q.2.2.2, rfl⟩)
  rintro _ ⟨Q, hQP, h2, h3, rfl⟩
  exact CFSG.LargeEvenClassification.Helpers.eligible_normalizer_le_weak_core P Q ⟨hQP, h2, h3⟩

end CFSG.LocalAnalysis.GLTheoremB

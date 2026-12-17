module

public import CFSG.Assembly.GL83LieDefs

namespace CFSG.LocalAnalysis.GLTheoremA
open scoped commutatorElement
open CFSG.Assembly

public theorem lemma119_recipeUnitary_inn {d n : ℕ} {Q : LargeEvenRawCont}
    (h : LargeEvenRecipeUnitary d (2 ^ n) Q) :
    LargeEvenRecipeUnitary d (2 ^ n) fun R _ I F => Q R I F ∧ LargeEvenInnSet R ⊆ I := by
  obtain ⟨K, hF, hfin, hK, hQ⟩ := h
  have hc : CharP K 2 := StandardType.TwE6FieldCore.charP_two_of_card_sq hK
  exact ⟨K, hF, hfin, hK, ⟨hQ, lemma119_innSet_su _ le_rfl⟩⟩

end CFSG.LocalAnalysis.GLTheoremA

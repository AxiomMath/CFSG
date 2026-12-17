module

public import CFSG.Quasithin.Background.B5NonInputs
public import CFSG.Quasithin.Background.G10FifteenInputs
public import CFSG.Quasithin.Background.G11BridgeSQTK

public section

namespace CFSG.Quasithin

namespace SzG11

open CFSG
open scoped commutatorElement

theorem layer_top_of_isQuasisimple {Q : Type*} [Group Q] (h : IsQuasisimple Q) :
    layer ↥(⊤ : Subgroup Q) = ⊤ := by
  have h1 : IsQuasisimple ↥(⊤ : Subgroup Q) :=
    LocalCores.isQuasisimple_of_mulEquiv Subgroup.topEquiv.symm h
  have h2 : IsQuasisimple ↥(⊤ : Subgroup ↥(⊤ : Subgroup Q)) :=
    LocalCores.isQuasisimple_of_mulEquiv Subgroup.topEquiv.symm h1
  exact eq_top_iff.mpr (LocalCores.component_le_layer
    (⟨h2, Subgroup.IsSubnormal.top⟩ : IsComponent (⊤ : Subgroup ↥(⊤ : Subgroup Q))))

theorem sectionSQTInput_of_asA21 (h : AsA21SQTKSection) : G11.SectionSQTInput := by
  intro X _ _ hX H N _ hsimple hnab
  have hq : IsQuasisimple (H ⧸ N) := LocalAnalysis.RankThreeTheoremC.zja_isQuasisimple_of_simple hnab
  have hX' : SQTKGroup X := ⟨G11.tc_of_isStronglyQuasithin hX.1, hX.2⟩
  have key := h X hX' H (H ⧸ N) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (⊤ : Subgroup (H ⧸ N)) (layer_top_of_isQuasisimple hq)
    (by
      have : Subsingleton ((H ⧸ N) ⧸ (⊤ : Subgroup (H ⧸ N))) :=
        QuotientGroup.subsingleton_quotient_top
      exact IsPGroup.of_card (n := 0) (by rw [pow_zero]; exact Nat.card_unique))
  exact G11.isStronglyQuasithin_of_tc key.1

end SzG11

end CFSG.Quasithin
